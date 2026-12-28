import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1271 : Erdos1011Row := ⟨[(15, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1272 : Erdos1011Row := ⟨[(16, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1274 : Erdos1011Row := ⟨[(35, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1275 : Erdos1011Row := ⟨[(36, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1278 : Erdos1011Row := ⟨[(59, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1279 : Erdos1011Row := ⟨[(69, (1 : Int)), (718, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1281 : Erdos1011Row := ⟨[(45, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1285 : Erdos1011Row := ⟨[(59, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1286 : Erdos1011Row := ⟨[(69, (1 : Int)), (724, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1289 : Erdos1011Row := ⟨[(15, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1290 : Erdos1011Row := ⟨[(16, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1292 : Erdos1011Row := ⟨[(45, (1 : Int)), (726, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1271,n41SharedConditionalS10A5L5R255J229T2Kind0Row1272,n41SharedConditionalS10A5L5R255J229T2Kind0Row1274,n41SharedConditionalS10A5L5R255J229T2Kind0Row1275,n41SharedConditionalS10A5L5R255J229T2Kind0Row1278,n41SharedConditionalS10A5L5R255J229T2Kind0Row1279,n41SharedConditionalS10A5L5R255J229T2Kind0Row1281,n41SharedConditionalS10A5L5R255J229T2Kind0Row1285,n41SharedConditionalS10A5L5R255J229T2Kind0Row1286,n41SharedConditionalS10A5L5R255J229T2Kind0Row1289,n41SharedConditionalS10A5L5R255J229T2Kind0Row1290,n41SharedConditionalS10A5L5R255J229T2Kind0Row1292]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1271, 1272, 1274, 1275, 1278, 1279, 1281, 1285, 1286, 1289, 1290, 1292] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1271_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1271 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1271_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1272_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1272 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1272_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1274_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1274 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1274_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1275_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1275 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1275_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1278_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1278 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1278_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1279_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1279 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1279_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1281_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1281 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1281_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1285_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1285 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1285_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1286_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1286 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1286_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1289_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1289 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1289_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1290_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1290 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1290_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1292_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1292 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk42_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1292_sub
end ProofLab.Erdos1011N41
