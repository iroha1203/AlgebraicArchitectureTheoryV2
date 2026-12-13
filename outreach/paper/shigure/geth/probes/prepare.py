"""Build two Geth test executables, changing only the entry measurement."""
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent
WORK = Path(sys.argv[2]).resolve()
WORK.mkdir()
pristine = WORK / 'pristine'
pristine.mkdir()
subprocess.run(['git', '-C', sys.argv[1], 'archive', '-o', WORK / 'geth.tar',
                '2a2b0419fb966c54fb86b17bbccea743a45b4d2a'], check=True)
subprocess.run(['tar', '-xf', WORK / 'geth.tar', '-C', pristine], check=True)
subprocess.run([sys.executable, '-B', HERE.parent / 'positions/prepare.py', pristine, WORK],
               env=dict(os.environ, PYTHONPATH=str(HERE.parent)), check=True)

tree = WORK / 'switches'
test = tree / 'core/position_test.go'
code = test.read_text()
first = code.index('amount := uint64(1)')
last = code.index('for _, tc := range', first)
# Keep all 16 positions, including the ones with amount zero.
code = code[:first] + '''
    amounts := strings.Split(mode, ",")
    if len(amounts) != len(placement) { t.Fatal(line) }
    for _, s := range amounts {
        amount, err := strconv.ParseUint(s, 10, 64)
        if err != nil { t.Fatal(err) }
        payments = append(payments, payment{a, amount})
    }
    types.ProbeEntry = "-"
''' + code[last:]
code = code.replace('"os"', '"os"\n "strconv"')
code = code.replace('fmt.Println("ITEM", tc.name, i, w.Index, w.Address.Hex(), w.Amount)', '')
code = code.replace('Hex(), hash)', 'Hex(), hash, types.ProbeEntry)')
assert 'fmt.Println("ITEM"' not in code and code.count('ProbeEntry') == 2
test.write_text(code)
with (tree / 'core/types/position_probe.go').open('a') as f:
    print('var ProbeEntry string', file=f)
subprocess.run(['gofmt', '-w', test], check=True)
beacon = tree / 'consensus/beacon/consensus.go'
call = '\tbeacon.Finalize(chain, header, state, txs, uncles, withdrawals)'
for name in ['plain', 'entry']:
    if name == 'entry':
        text = beacon.read_text()
        assert text.count(call) == 1
        beacon.write_text(text.replace(call, '''
        if types.ProbeEntry != "-" { panic("repeated entry") }
        types.ProbeEntry = state.GetBalance(common.Address{0xaa}).String()
''' + call))
    exe = WORK / (name + '.test')
    subprocess.run(['go', 'test', '-c', '-o', exe, './core'], cwd=tree,
                   env=dict(os.environ, GOWORK='off', GOMAXPROCS='2'), check=True)
    if sys.platform == 'darwin':
        subprocess.run(['codesign', '-f', '-s', '-', exe], check=True)
