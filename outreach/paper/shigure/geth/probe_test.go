// Copy into Geth core/ only in an isolated experiment directory.
package core

import (
	"fmt"
	"math/big"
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

func TestShigurePilot(t *testing.T) {
	a, b := common.Address{0xaa}, common.Address{0xbb}
	type payment struct {
		to     common.Address
		amount uint64
	}
	for _, tc := range []struct {
		name     string
		offset   int64
		payments []payment
		transfer bool
	}{
		{"before", -1, nil, false},
		{"empty", 0, nil, false},
		{"single", 0, []payment{{a, 42}}, false},
		{"repeat", 1, []payment{{a, 12}, {a, 30}}, false},
		{"split", 1, []payment{{a, 12}, {b, 30}}, false},
		{"reverse", 1, []payment{{b, 30}, {a, 12}}, false},
		{"transfer", 1, []payment{{a, 12}, {a, 30}}, true},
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
				for _, p := range tc.payments {
					bg.AddWithdrawal(&types.Withdrawal{Address: p.to, Amount: p.amount})
				}
			})
			defer db.Close()
			block := blocks[0]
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
