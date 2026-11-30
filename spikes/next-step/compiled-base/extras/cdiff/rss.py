import resource, subprocess, sys, time
t = time.time(); r = subprocess.run(sys.argv[2:], capture_output=True, text=True)
print(f"{sys.argv[1]} exit={r.returncode} maxrss_mib={resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss/1024:.0f} secs={time.time()-t:.1f} out='{r.stdout.strip()[-60:]}'")
