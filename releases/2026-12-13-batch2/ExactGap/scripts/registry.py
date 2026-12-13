"""Read-only keyword search. May give different results as Palomar updates."""
import datetime,json,hashlib,urllib.parse,subprocess
print('Direct keyword screen of public Palomar results. Limited search, not proof of absence.')
for q in ('annihilation number','2-domination number','annihilation number order','2-domination','annihilation number exact','annihilation number minimum order'):
    u='https://data.palomar-registry.org/api/v1/results?q='+urllib.parse.quote(q)
    try:
        b=subprocess.check_output(['curl','-fsSL','--retry','1','--max-time','20',u])
        j=json.loads(b)
        print(datetime.datetime.now(datetime.timezone.utc).isoformat(),u)
        print('sha256',hashlib.sha256(b).hexdigest(),'revision',j['revision'],'release',j['release'],'count',len(j['entries']),'next?',bool(j['next']),'dropped',j['dropped'])
        for v in j['entries']:print(' ',v['id'],v['title'])
    except (subprocess.CalledProcessError,ValueError,KeyError) as e:
        print('query failed',u,type(e).__name__)
