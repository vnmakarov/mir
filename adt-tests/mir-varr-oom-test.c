/* Regression tests for out-of-memory handling in the typed varr macros
   (mir-varr.h).

   Custom allocators may fail: MIR_malloc and MIR_realloc can return NULL. The varr
   create/expand/tailor operations used to store the NULL result and only fail much later on a NULL
   dereference (and create also leaked the VARR header).  Each operation must now report "varr: no
   memory" and exit(1) cleanly at the point of the failed allocation.

   mir_varr_error() exits directly rather than going through the MIR error function, so it cannot be
   caught in-process.  Each scenario therefore runs in a forked child and the parent checks that the
   child exited cleanly with status 1 rather than dying on a signal. */

#include <stdio.h>
#include <stdlib.h>
#include "mir-alloc.h"
#include "mir-varr.h"

#include "mir-alloc-default.c"

DEF_VARR (int);

#if defined(_WIN32)

int main (void) {
  printf ("varr-oom-test: skipped: needs fork() to survive varr OOM exit(1)\n");
  return 0;
}

#else

#include <unistd.h>
#include <sys/wait.h>

/* An allocator wrapping the default one that fails its fail_on-th allocation operation (1-based);
   fail_on == 0 never fails.  The struct MIR_alloc must be the first member so &fa.alloc is a valid
   MIR_alloc_t. */
struct fail_alloc {
  struct MIR_alloc alloc;
  int count;   /* allocation operations served so far */
  int fail_on; /* the count-th operation fails; 0 never fails */
};

static void *fail_malloc (size_t size, void *user_data) {
  struct fail_alloc *fa = (struct fail_alloc *) user_data;

  fa->count++;
  if (fa->fail_on != 0 && fa->count == fa->fail_on) return NULL;
  return default_alloc.malloc (size, default_alloc.user_data);
}

static void *fail_calloc (size_t num, size_t size, void *user_data) {
  struct fail_alloc *fa = (struct fail_alloc *) user_data;

  fa->count++;
  if (fa->fail_on != 0 && fa->count == fa->fail_on) return NULL;
  return default_alloc.calloc (num, size, default_alloc.user_data);
}

static void *fail_realloc (void *ptr, size_t old_size, size_t new_size, void *user_data) {
  struct fail_alloc *fa = (struct fail_alloc *) user_data;

  fa->count++;
  if (fa->fail_on != 0 && fa->count == fa->fail_on) return NULL;
  return default_alloc.realloc (ptr, old_size, new_size, default_alloc.user_data);
}

static void fail_free (void *ptr, void *user_data) {
  (void) user_data;
  default_alloc.free (ptr, default_alloc.user_data);
}

/* Scenario 1: the second allocation in VARR_CREATE (the data buffer) fails.
   Scenario 2: the first VARR_EXPAND after a successful create fails.
   Scenario 3: the first VARR_TAILOR after a successful create fails.

   In each case the fixed code must exit(1) at the point of the failure.  If an operation returns
   despite the failed allocation, the varr data pointer is NULL and the volatile access below (which
   the compiler cannot elide) crashes, exposing the old behavior instead of a clean exit. */
static void run_scenario (int which) {
  struct fail_alloc fa;
  MIR_alloc_t alloc;
  VARR (int) *v = NULL;
  int dummy;

  fa.alloc.malloc = fail_malloc;
  fa.alloc.calloc = fail_calloc;
  fa.alloc.realloc = fail_realloc;
  fa.alloc.free = fail_free;
  fa.alloc.user_data = &fa;
  fa.count = 0;
  fa.fail_on = which == 1 ? 2 : 3;
  alloc = &fa.alloc;

  if (which == 1)
    VARR_CREATE (int, v, alloc, 4);
  else {
    VARR_CREATE (int, v, alloc, 4); /* serves allocations 1 and 2 */
    if (which == 2)
      VARR_EXPAND (int, v, 100);
    else
      VARR_TAILOR (int, v, 100);
  }
  /* Read through a volatile pointer: a plain VARR_GET load could be optimized away since its result
     is unused, hiding the NULL data pointer. */
  dummy = *(volatile int *) VARR_ADDR (int, v);
  (void) dummy;
  _exit (0); /* not reached: the operation must not return on OOM */
}

static int run_child (int which) {
  pid_t pid = fork ();
  int wstat = 0;

  if (pid < 0) {
    perror ("fork");
    return -1;
  }
  if (pid == 0) {
    run_scenario (which);
    _exit (0);
  }
  if (waitpid (pid, &wstat, 0) < 0) {
    perror ("waitpid");
    return -1;
  }
  return wstat;
}

int main (void) {
  int which, failures = 0;

  for (which = 1; which <= 3; which++) {
    int wstat = run_child (which);
    int ok = wstat >= 0 && WIFEXITED (wstat) && WEXITSTATUS (wstat) == 1;

    if (!ok) {
      printf (
        "FAIL: scenario %d: the child did not exit(1) cleanly on varr OOM"
        " (wstat=%#x)\n",
        which, wstat);
      failures++;
    }
  }
  if (failures == 0) {
    printf ("varr-oom-test: OK\n");
    return 0;
  }
  printf ("varr-oom-test: %d failure(s)\n", failures);
  return 1;
}

#endif
