set -x
H=$PWD/harness/tomldiff; W=$PWD/w; mkdir -p $W; cd $W
git clone -q --depth 1 https://github.com/toml-lang/toml-test tt
# rust
cargo new -q rs && cd rs && cargo add -q toml && cp $H/rs_main.rs src/main.rs && cargo build -q --release; cd ..
# go
mkdir go && cd go && cp $H/go_main.go main.go && go mod init d && go mod tidy -e && go build -o gotoml . ; cd ..
cp -r tt/tests/valid tt/tests/invalid corp_seed 2>/dev/null || mkdir corp_seed
cp -r tt/tests/valid tt/tests/invalid corp_seed
python3 -V
for seed in $(seq 1 ${N:-6}); do
  python3 $H/mut.py corp_seed m$seed ${M:-20000} $seed
  find m$seed -name '*.toml' | sort > l$seed
  python3 $H/py_main.py l$seed > py$seed &
  ./rs/target/release/rs l$seed > rs$seed &
  ./go/gotoml l$seed > go$seed &
  wait
  paste -d' ' py$seed <(cut -d' ' -f2 rs$seed) <(cut -d' ' -f2,3 go$seed) | awk '{k=$2$3$4$5; c[k]++; if(k!="YYYY"&&1)print}' > dis$seed
  wc -l dis$seed
done
mkdir -p out; cat dis* > out/dis.txt; for f in $(cat dis* | awk '{k=$2$3$4$5; if(k!="NNNN"&&k!="NYYY"&&k!="NNYN")print $1}' | sort -u | head -300; cat dis* | awk '{k=$2$3$4$5; if(k=="NNYN"||k=="NYYY")print $1}' | sort -u | head -40); do cp $f out/$(basename $f); done; cat dis* | awk "{print \$2\$3\$4\$5}" | sort | uniq -c | tee out/tally.txt
