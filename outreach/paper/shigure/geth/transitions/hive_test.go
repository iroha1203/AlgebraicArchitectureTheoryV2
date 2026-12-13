// run_hive.py adds the reference implementation from a pinned copy of Hive.
package catalyst

import (
	"fmt"
	"math/big"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/beacon"
	"github.com/ethereum/go-ethereum/core/types"
	"github.com/ethereum/go-ethereum/rpc"
)

func TestShigureHive(t *testing.T) {
	for _, path := range []string{"Go", "RPC"} {
		for _, tc := range []struct {
			name   string
			offset int64
			spec   WithdrawalsBaseSpec
		}{
			{"before-empty", -1, WithdrawalsBaseSpec{}},
			{"empty", 0, WithdrawalsBaseSpec{}},
			{"single", 0, WithdrawalsBaseSpec{WithdrawalsPerBlock: 64, WithdrawableAccountCount: 1}},
			{"two", 0, WithdrawalsBaseSpec{WithdrawalsPerBlock: 64, WithdrawableAccountCount: 2}},
			{"zero", 0, WithdrawalsBaseSpec{WithdrawalsPerBlock: 64, WithdrawableAccountCount: 2, WithdrawAmounts: []uint64{0, 1}}},
		} {
			t.Run(path+"/"+tc.name, func(t *testing.T) {
				genesis, blocks := generateMergeChain(10, true)
				last := blocks[len(blocks)-1]
				activation := last.Time() + 5
				genesis.Config.ShanghaiTime = &activation
				node, service := startEthService(t, genesis, blocks)
				defer node.Close()
				service.Merger().ReachTTD()
				api := NewConsensusAPI(service)
				items, _ := tc.spec.GenerateWithdrawalsForBlock(0, big.NewInt(0x1000))
				var client *rpc.Client
				if path == "RPC" {
					server := rpc.NewServer()
					defer server.Stop()
					if err := server.RegisterName("engine", api); err != nil {
						t.Fatal(err)
					}
					client = rpc.DialInProc(server)
					defer client.Close()
				}
				fc := beacon.ForkchoiceStateV1{HeadBlockHash: last.Hash()}
				attrs := &beacon.PayloadAttributes{Timestamp: uint64(int64(activation) + tc.offset), Withdrawals: items}
				var reply beacon.ForkChoiceResponse
				var err error
				if client == nil {
					reply, err = api.ForkchoiceUpdatedV2(fc, attrs)
				} else {
					err = client.Call(&reply, "engine_forkchoiceUpdatedV2", fc, attrs)
				}
				if err != nil || reply.PayloadID == nil {
					t.Fatalf("forkchoice: %v, %v", reply, err)
				}
				var payload *beacon.ExecutionPayloadEnvelope
				if client == nil {
					payload, err = api.GetPayloadV2(*reply.PayloadID)
				} else {
					err = client.Call(&payload, "engine_getPayloadV2", *reply.PayloadID)
				}
				if err != nil {
					t.Fatal(err)
				}
				data := payload.ExecutionPayload
				if data.Withdrawals == nil || len(data.Withdrawals) != len(items) {
					t.Fatal("unexpected withdrawal list")
				}
				for i, w := range items {
					if *w != *data.Withdrawals[i] {
						t.Fatal("withdrawal changed")
					}
				}
				var status beacon.PayloadStatusV1
				if client == nil {
					status, err = api.NewPayloadV2(*data)
				} else {
					err = client.Call(&status, "engine_newPayloadV2", *data)
				}
				if err != nil {
					t.Fatal(err)
				}
				if tc.offset < 0 {
					if status.ValidationError == nil {
						t.Fatal("expected a validation error in the result")
					}
					fmt.Println("REASON", path, *status.ValidationError)
					fmt.Println("EXT", path, tc.name, len(items), reply.PayloadStatus.Status, status.Status, "-", "-", "-", "-")
					return
				}
				if status.Status != beacon.VALID {
					t.Fatal(status)
				}
				db, err := service.BlockChain().StateAt(data.StateRoot)
				if err != nil {
					t.Fatal(err)
				}
				history := WithdrawalsHistory{1: items}
				a, b := common.BigToAddress(big.NewInt(0x1000)), common.BigToAddress(big.NewInt(0x1001))
				wantA, wantB := history.GetExpectedAccountBalance(a, 1), history.GetExpectedAccountBalance(b, 1)
				fmt.Println("EXT", path, tc.name, len(items), reply.PayloadStatus.Status, status.Status,
					wantA, wantB, db.GetBalance(a), db.GetBalance(b))
				if wantA.Cmp(db.GetBalance(a)) != 0 || wantB.Cmp(db.GetBalance(b)) != 0 {
					t.Fatal("unexpected credit")
				}
			})
		}
	}
}
