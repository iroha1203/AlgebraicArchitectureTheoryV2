// Installed only in the disposable core/ directories by run.py.
package core

import (
	"encoding/json"
	"fmt"
	"math/big"
	"os"
	"path/filepath"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/consensus"
	"github.com/ethereum/go-ethereum/consensus/beacon"
	"github.com/ethereum/go-ethereum/consensus/ethash"
	"github.com/ethereum/go-ethereum/core/rawdb"
	"github.com/ethereum/go-ethereum/core/state"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/core/vm"
	"github.com/ethereum/go-ethereum/params"
	"github.com/ethereum/go-ethereum/rlp"
)

// The old version lacks beacon.NewFaker. Give both versions the same
// post-merge difficulty when GenerateChain uses its fake chain reader.
type transitionEngine struct{ *beacon.Beacon }

func (transitionEngine) CalcDifficulty(consensus.ChainHeaderReader, uint64, *types.Header) *big.Int {
	return new(big.Int)
}

func TestShigureTransition(t *testing.T) {
	dir, mode := os.Getenv("SHIGURE_DIR"), os.Getenv("SHIGURE_MODE")
	activation := uint64(10)
	cfg := *params.AllEthashProtocolChanges
	cfg.ShanghaiTime = &activation
	cfg.TerminalTotalDifficulty = new(big.Int)
	cfg.TerminalTotalDifficultyPassed = true
	account := common.Address{0xaa}
	genesis := &Genesis{Config: &cfg, Alloc: GenesisAlloc{account: {Balance: big.NewInt(7)}}}
	engine := transitionEngine{beacon.New(ethash.NewFaker())}
	check := func(err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	record := func(row ...any) {
		data, err := json.Marshal(row)
		check(err)
		fmt.Println("RESULT", string(data))
	}
	if mode == "build" || mode == "pair" {
		for _, input := range [][2]int64{{9, 0}, {10, 0}, {10, 42}, {11, 0}, {11, 42}} {
			ts, amount := input[0], input[1]
			if (os.Getenv("SHIGURE_VERSION") == "P" && amount > 0) || (mode == "pair" && ts != 10) {
				continue
			}
			db, blocks, _ := GenerateChainWithGenesis(genesis, engine, 1, func(_ int, bg *BlockGen) {
				bg.OffsetTime(ts - int64(activation))
				// INSERT_WITHDRAWAL
			})
			defer db.Close()
			block := blocks[0]
			st, err := state.New(block.Root(), state.NewDatabase(db), nil)
			check(err)
			data, err := rlp.EncodeToBytes(block)
			check(err)
			name := fmt.Sprintf("%s-%d-%d.rlp", os.Getenv("SHIGURE_VERSION"), ts, amount)
			check(os.WriteFile(filepath.Join(dir, name), data, 0600))
			record("build", name, block.Time(), st.GetBalance(account), block.Root().Hex())
		}
	}
	if mode == "build" {
		return
	}
	files, err := filepath.Glob(filepath.Join(dir, "*.rlp"))
	check(err)
	for _, path := range files {
		name := filepath.Base(path)
		data, err := os.ReadFile(path)
		check(err)
		var b types.Block
		if err := rlp.DecodeBytes(data, &b); err != nil {
			record("read", name, "decode", err.Error(), nil, nil)
			continue
		}
		db := rawdb.NewMemoryDatabase()
		defer db.Close()
		chain, err := NewBlockChain(db, nil, genesis, nil, engine, vm.Config{}, nil, nil)
		check(err)
		defer chain.Stop()
		if err := engine.VerifyHeader(chain, b.Header(), true); err != nil {
			record("read", name, "header", err.Error(), nil, nil)
			continue
		}
		validator := NewBlockValidator(&cfg, chain, engine)
		check(validator.ValidateBody(&b))
		s, err := chain.State()
		check(err)
		receipts, _, gas, err := NewStateProcessor(&cfg, chain, engine).Process(&b, s, vm.Config{})
		check(err)
		status, reason := "ok", ""
		if err := validator.ValidateState(&b, s, receipts, gas); err != nil {
			status, reason = "state", err.Error()
		}
		record("read", name, status, reason, s.GetBalance(account), s.IntermediateRoot(true).Hex())
	}
}
