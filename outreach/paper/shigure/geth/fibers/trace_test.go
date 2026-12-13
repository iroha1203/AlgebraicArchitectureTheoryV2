// Copied into an isolated Geth core package by measure.py.
package core

import (
	"fmt"
	"math/big"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus/beacon"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/crypto"
	"github.com/ethereum/go-ethereum/params"
)

func TestShigureTrace(t *testing.T) {
	cfg := *params.AllEthashProtocolChanges
	activation := uint64(10)
	cfg.ShanghaiTime = &activation
	cfg.TerminalTotalDifficulty = big.NewInt(0)
	cfg.TerminalTotalDifficultyPassed = true
	key, err := crypto.ToECDSA(common.BigToHash(big.NewInt(1)).Bytes())
	if err != nil {
		t.Fatal(err)
	}
	a := common.Address{0xaa}
	sender := crypto.PubkeyToAddress(key.PublicKey)
	genesis := &Genesis{Config: &cfg, Alloc: GenesisAlloc{
		a: {Balance: big.NewInt(7)}, sender: {Balance: big.NewInt(1e18)},
	}}
	fmt.Println("ROW empty", genesis.Alloc[a].Balance)
	var visit func(string)
	visit = func(word string) {
		db, blocks, _ := GenerateChainWithGenesis(genesis, beacon.NewFaker(), len(word), func(i int, bg *BlockGen) {
			if word[i] == 'W' {
				bg.AddWithdrawal(&types.Withdrawal{Address: a, Amount: 42})
				return
			}
			tx := types.NewTransaction(bg.TxNonce(sender), a, big.NewInt(5), 21000, big.NewInt(2000000000), nil)
			signed, err := types.SignTx(tx, types.LatestSigner(&cfg), key)
			if err != nil {
				t.Fatal(err)
			}
			bg.AddTx(signed)
		})
		last, err := state.New(blocks[len(word)-1].Root(), state.NewDatabase(db), nil)
		if err != nil {
			t.Fatal(err)
		}
		fmt.Println("ROW", word, last.GetBalance(a))
		db.Close()
		if len(word) < 4 {
			visit(word + "T")
			visit(word + "W")
		}
	}
	visit("T")
	visit("W")
}
