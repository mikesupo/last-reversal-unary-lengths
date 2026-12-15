"""The last reversal with unary lengths, v1.0. Rebuild with python run_review.py --lean"""
import argparse, hashlib, os, re, shutil, subprocess, sys, tempfile
from pathlib import Path
ROOT=Path(__file__).resolve().parent
PY=[sys.executable,'-B','-X','utf8']

def require(ok,msg):
    if not ok:raise RuntimeError(msg)
def digest(f):return hashlib.sha256(f.read_bytes()).hexdigest()
def verify(path):
    for line in (path/'SHA256SUMS.txt').read_text(encoding='utf-8-sig').splitlines():
        h,name=line.split('  ',1)
        require(digest(path/name)==h,'Hash mismatch in '+name)

def run(cwd,cmd,env=None):
    result=subprocess.run(cmd,cwd=cwd,env=env,encoding='utf8',text=True,capture_output=True)
    require(result.returncode==0 and not result.stderr.strip(),
            'Command failed or reported stderr\n'+str(cmd)+'\n'+result.stdout+'\n'+result.stderr)
    return result.stdout.strip()

def lean_checks(base,lean):
    # Use an empty build directory for local modules.
    clean=base/'lean-build'
    clean.mkdir()
    env=dict(os.environ,LEAN_PATH=str(clean))
    def compile_lean(*args):
        res=run(clean,[lean,*args],env)
        require(all(bad not in res for bad in ['warning:','error:','sorryAx']),res)
        return res
    version=compile_lean('--version')
    print(version,flush=True)
    require('version 4.19.0,' in version,'Need Lean 4.19.0')
    reviewed=[("Interlacing",22),("CommonMiddle",3),("DoubledOrdering",6),
       ("Packing",2),("Counting",2),("UnaryWalls",3),("UnaryAlternating",3),
       ("ThreePartition",5),("Separation",2),("DoubleCounts",2),("Ablation",2)]
    def module(src,n):
        txt=src.read_text(encoding='utf-8-sig')
        require(not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|extern)\b',txt),
                'Inspect '+src.name)
        require(txt.count('#print axioms')==n,'Report count in source '+src.name)
        shutil.copy2(src,clean/src.name)
        out=compile_lean('-o',src.stem+'.olean',src.name)
        reports=[s for s in out.splitlines() if 'axioms' in s]
        require(len(reports)==n,out)
        for line in reports:
            if 'does not depend on any axioms' in line:continue
            m=re.search(r'depends on axioms: \[(.*?)\]',line)
            require(m and set(m.group(1).split(', '))<={'propext','Classical.choice','Quot.sound'},line)
        print(src.name,'PASS',n,'reports',flush=True)
        print(out,flush=True)
    for name,count in reviewed:module(ROOT/(name+'.lean'), count)
    print('First group complete. 11 files, 52 selected reports.',flush=True)
    module(ROOT/'UnequalRows.lean',2)
    print('Building the two-row equivalence.',flush=True)
    module(ROOT/'RowData.lean',2)
    module(ROOT/'SplitRows.lean',3)
    module(ROOT/'JoinRows.lean',4)
    module(ROOT/'SignedRows.lean',2)
    new=[('ExactGroups', 1), ('PackRows', 1), ('AuxTags', 1), ('AuxValues', 1), ('AuxWeight', 1), ('AuxDecode', 2), ('AuxBuild', 2), ('AuxGroups', 2), ('AuxEven', 3), ('AuxPad', 2), ('AuxReduction', 3), ('AuxSize', 1), ('SourceCheck', 6), ('Endpoint', 2), ('ClaudeControls', 10), ('Perturbation', 3)]
    for name,count in new:module(ROOT/(name+'.lean'),count)
    checkfile=clean/'Statement.lean'
    checkfile.write_text('''import SourceCheck
import Endpoint
import ClaudeControls
import Perturbation
#check ClaudeFive.wallShape
#check ClaudeFive.freeShape
#check ClaudeFive.validOfInstance
#check ClaudeFive.rejectedOut
#check ClaudeFive.missingOut
#check ClaudeFive.rejectedNo
#check ClaudeFive.controlOrder
#check ClaudeFive.controlCount
#check ClaudeFive.tight
#check ClaudeFive.tightBlocked
#check Unary.gapWitness
#check Unary.gapCriterion
#check Unary.closedGapCriterion
#check DoubledOrdering.endpointBound
#check DoubledOrdering.doubleBlocked
#print Unary.Data
#print Unary.Data.walls
#print Unary.Data.inBand
#print DoubledOrdering.orderable
#print DoubledOrdering.accepts
#check Unary.Data.doubledSignedRows
#check Unary.Data.recoverSecond
#check Unary.Data.doubledRowsIff
#print Unary.Instance
#print Unary.threePartition
#print Unary.triples
#print Unary.Instance.doubledOutput
#print Unary.Instance.rowData
#print Unary.Instance.padded
#print Unary.Instance.aux
#print Unary.Instance.A
#print Unary.Instance.val
#print Unary.Instance.plusOne
#print Unary.Instance.extras
#print Unary.Instance.shift
#print Unary.Instance.s
#print Unary.Instance.B
#print Unary.Instance.M
#print Unary.Instance.J
#print Unary.Instance.top
#print Unary.Instance.F
#print Unary.Instance.site
#print Unary.Instance.allItems
#print Unary.Instance.labels
#print Unary.HasExactPacking
#print Unary.groups
#print Unary.Data.packedRows
#print Unary.Data.pack
#print PrefixArithmetic.attainable
#print PrefixArithmetic.interlaces
#print Unary.Source.Record
#print Unary.Source.Valid
#print Unary.Source.yes
#print Unary.Source.total
#print Unary.Source.wall
#print Unary.Source.free
#print Unary.Source.doubled
#print Unary.Source.shape
#check Unary.Source.twoReject
#check Unary.Source.fourReject
#check Unary.Source.wallIff
#check Unary.Source.freeIff
#check Unary.Source.doubledIff
#check Unary.Source.doubledShape
#check Unary.Instance.strongWall
#check Unary.Instance.strongAlternating
#print Unary.Instance.capMarks
#print Unary.Instance.capX
#print Unary.Instance.capB
#print Unary.Instance.capTop
#check Unary.rowsToPacking
#check Unary.packingToRows
#check Unary.Instance.certifyGroup
#check Unary.Instance.inventoryWeight
#check Unary.Instance.auxPackingIff
#check Unary.Instance.padEvenIff
#check Unary.Instance.strongDoubled
#check Unary.Instance.doubledShape
#check Unary.Instance.doubledSize
#check Unary.Instance.unaryBound
''',encoding='utf8')
    print(compile_lean('Statement.lean'),flush=True)
    print('Clean build complete. 32 proof modules, 106 selected reports.',flush=True)
    shutil.copy2(ROOT/'RecordExamples.lean',clean/'RecordExamples.lean')
    exe_output=compile_lean('RecordExamples.lean')
    (clean/'maps.txt').write_text(exe_output,encoding='utf8')
    maps=run(clean,PY+[str(ROOT/'source_check.py'),'maps.txt'])
    require('all 16 cases agree: True | 1316 entries compared' in maps, 'record mismatch')
    print(maps,flush=True)
    shutil.copy2(ROOT/'CrossCheck.lean',clean/'CrossCheck.lean')
    run(clean,PY+[str(ROOT/'encoder_compare.py'),'write',str(ROOT)])
    computed=compile_lean('--run','CrossCheck.lean','compare_input.txt')
    (clean/'lean_output.txt').write_text(computed,encoding='utf8')
    result=run(clean,PY+[str(ROOT/'encoder_compare.py'),'check',str(ROOT)])
    require(result.endswith('PASS.'),result)
    print(result,flush=True)


def python_checks(base):
    print("Python",sys.version.split()[0],flush=True)
    for name,options,marker in [
        ("separate.py", [], "Direct doubled-order check PASS."),
        ("ablation.py", [], "False positives 11 of 11"),
        ("doubled_unary.py", [], "230 YES witnesses checked"),
        ("check02.py", ["--csv"], "Length 852"),
        ("gap_check.py", [], "1620 parameter choices"),
        ("sweep.py", ["200"], "All page 12 checks passed.")
    ]:
        res=run(base,PY+[str(ROOT/name),*options])
        print(name,res,sep="\n",flush=True)
        require(marker in res,"Missing check in "+name)
        if name=="check02.py":
            expected=(ROOT/"Witness852.csv").read_text(encoding="utf-8-sig").splitlines()
            generated=(base/"Witness852.csv").read_text(encoding="utf-8-sig").splitlines()
            require(generated==expected,"Witness mismatch")
    print("Python checks complete.",flush=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--lean",nargs="?",const="lean",metavar="PATH",help="Build all proof modules with Lean 4.19.0.")
    args=p.parse_args()
    verify(ROOT)
    print("SHA-256 manifest verified.",flush=True)
    with tempfile.TemporaryDirectory(prefix="SAIL_LastReversal_") as tmp:
        base=Path(tmp)
        if args.lean:
            exe=shutil.which(args.lean)
            require(exe is not None,"Supply the path to a Lean 4.19.0 executable.")
            lean_checks(base,str(Path(exe).absolute()))
        else:print("Python checks only. Use --lean to run the formal proofs.",flush=True)
        python_checks(base)
