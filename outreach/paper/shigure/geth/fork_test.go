// Copy into a disposable eth/catalyst package at the Shanghai introduction.
package catalyst

import (
	"fmt"
	"testing"

	"github.com/ethereum/go-ethereum/common"
	"github.com/ethereum/go-ethereum/core/beacon"
	"github.com/ethereum/go-ethereum/core/types"
)

func TestShigureFork(t *testing.T) {
	for _, dt := range []int64{-1, 0, 1} {
		for i, input := range [][]*types.Withdrawal{nil, {}, {{Address: common.Address{0xaa}, Amount: 42}}} {
			t.Run(fmt.Sprintf("%d/%d", dt, i), func(t *testing.T) {
				genesis, blocks := generateMergeChain(10, true)
				last := blocks[len(blocks)-1]
				activation := last.Time() + 5
				genesis.Config.ShanghaiTime = &activation
				node, service := startEthService(t, genesis, blocks)
				defer node.Close()
				service.Merger().ReachTTD()
				api := NewConsensusAPI(service)
				reply, err := api.ForkchoiceUpdatedV2(
					beacon.ForkchoiceStateV1{HeadBlockHash: last.Hash()},
					&beacon.PayloadAttributes{Timestamp: uint64(int64(activation) + dt), Withdrawals: input})
				if err != nil {
					fmt.Println("FORK", dt, i, "error", err)
					return
				}
				if reply.PayloadID == nil {
					t.Fatalf("no payload ID: %v", reply)
				}
				result, err := api.GetPayloadV2(*reply.PayloadID)
				if err != nil {
					t.Fatal(err)
				}
				items := result.ExecutionPayload.Withdrawals
				fmt.Println("FORK", dt, i, reply.PayloadStatus.Status, items == nil, len(items))
			})
		}
	}
}
