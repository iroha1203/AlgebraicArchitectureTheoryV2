// Copy into Geth core/ only in an isolated experiment directory.
package core

import (
	"fmt"
	"math/big"
	"os"
	"strings"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/beacon"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/params"
	"github.com/ethereum/go-ethereum/trie"
)

func TestPosition(t *testing.T) {
	a, b := common.Address{0xaa}, common.Address{0xbb}
	type payment struct {
		to     common.Address
		amount uint64
	}
	for _, line := range strings.Fields(os.Getenv("PROBE")) {
		pair := strings.Split(line, ":")
		label, placement, mode := pair[0], pair[1], pair[2]
		for i, bit := range []byte(placement) {
			if bit < '0' || bit > '7' {
				t.Fatal(line)
			}
			types.ProbeMask[i] = bit - '0'
		}
		payments := []payment{}
		amount := uint64(1)
		for i := range placement {
			to := a
			switch mode {
			case "mix", "tx":
				if (i%3 == 1) != (mode == "tx") {
					to = b
				}
				amount = uint64(17 + i*i + 2*i)
			case "repeat":
				amount = uint64(8 + (i % 4))
			case "cancel":
				amount = 0
				if i == 0 {
					amount = 37
				}
			default:
				if len(mode) != 1 || mode[0] < '1' || mode[0] > '7' {
					t.Fatal(mode)
				}
				if i > 0 {
					amount *= uint64(mode[0] - '0')
				}
			}
			payments = append(payments, payment{to, amount})
		}
		for _, tc := range []struct {
			name       string
			offset     int64
			payments   []payment
			transfer   bool
			sequential bool
		}{
			{label, 1, payments, mode == "tx", true},
		} {
			t.Run(tc.name, func(t *testing.T) {
				cfg := *params.AllEthashProtocolChanges
				activation := uint64(10)
				cfg.ShanghaiTime = &activation
				cfg.TerminalTotalDifficulty = big.NewInt(0)
				cfg.TerminalTotalDifficultyPassed = true
				key, err := crypto.ToECDSA(common.BigToHash(big.NewInt(1)).Bytes())
				if err != nil {
					t.Fatal(err)
				}
				sender := crypto.PubkeyToAddress(key.PublicKey)
				genesis := &Genesis{Config: &cfg, Alloc: GenesisAlloc{
					a: {Balance: big.NewInt(7)}, b: {Balance: big.NewInt(11)},
					sender: {Balance: big.NewInt(1e18)},
				}}
				engine := beacon.NewFaker()
				db, blocks, _ := GenerateChainWithGenesis(genesis, engine, 1, func(i int, bg *BlockGen) {
					bg.OffsetTime(tc.offset)
					if tc.transfer {
						tx := types.NewTransaction(0, a, big.NewInt(5), 21000, big.NewInt(2000000000), nil)
						signed, err := types.SignTx(tx, types.LatestSigner(&cfg), key)
						if err != nil {
							t.Fatal(err)
						}
						bg.AddTx(signed)
					}
					for i, p := range tc.payments {
						w := &types.Withdrawal{Address: p.to, Amount: p.amount}
						bg.AddWithdrawal(w)
						if tc.sequential {
							w.Index = uint64(i)
						}
					}
				})
				defer db.Close()
				block := blocks[0]
				if len(block.Withdrawals()) != len(tc.payments) {
					t.Fatal("length")
				}
				for i, w := range block.Withdrawals() {
					idx := uint64(0)
					if tc.sequential {
						idx = uint64(i)
					}
					if idx != w.Index || w.Address != tc.payments[i].to || w.Amount != tc.payments[i].amount {
						t.Fatal("encoded payment")
					}
					fmt.Println("ITEM", tc.name, i, w.Index, w.Address.Hex(), w.Amount)
				}
				built, err := state.New(block.Root(), state.NewDatabase(db), nil)
				if err != nil {
					t.Fatal(err)
				}
				fresh := rawdb.NewMemoryDatabase()
				defer fresh.Close()
				chain, err := NewBlockChain(fresh, nil, genesis, nil, engine, vm.Config{}, nil, nil)
				if err != nil {
					t.Fatal(err)
				}
				defer chain.Stop()
				replay, err := chain.State()
				if err != nil {
					t.Fatal(err)
				}
				_, _, gas, err := NewStateProcessor(&cfg, chain, engine).Process(block, replay, vm.Config{})
				if err != nil {
					t.Fatal(err)
				}
				hash := "-"
				if h := block.Header().WithdrawalsHash; h != nil {
					hash = h.Hex()
					if *h != types.DeriveSha(block.Withdrawals(), trie.NewStackTrie(nil)) {
						t.Fatal("withdrawals root")
					}
				}
				fmt.Println("ROW", tc.name, block.Time(), block.GasUsed(), gas,
					built.GetBalance(a), built.GetBalance(b), replay.GetBalance(a), replay.GetBalance(b),
					block.Root().Hex(), replay.IntermediateRoot(true).Hex(), hash)
			})
		}
	}
}
