import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L7R503J405T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1306 : Erdos1011Row := ⟨[(58, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1307 : Erdos1011Row := ⟨[(59, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1309 : Erdos1011Row := ⟨[(79, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1310 : Erdos1011Row := ⟨[(89, (1 : Int)), (1032, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1313 : Erdos1011Row := ⟨[(37, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1314 : Erdos1011Row := ⟨[(38, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1316 : Erdos1011Row := ⟨[(57, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1317 : Erdos1011Row := ⟨[(58, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1320 : Erdos1011Row := ⟨[(79, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1321 : Erdos1011Row := ⟨[(89, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1323 : Erdos1011Row := ⟨[(67, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L7R503J405T2Kind0Row1324 : Erdos1011Row := ⟨[(68, (1 : Int)), (1060, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51 : List Erdos1011Row := [n41SharedConditionalS10A5L7R503J405T2Kind0Row1306,n41SharedConditionalS10A5L7R503J405T2Kind0Row1307,n41SharedConditionalS10A5L7R503J405T2Kind0Row1309,n41SharedConditionalS10A5L7R503J405T2Kind0Row1310,n41SharedConditionalS10A5L7R503J405T2Kind0Row1313,n41SharedConditionalS10A5L7R503J405T2Kind0Row1314,n41SharedConditionalS10A5L7R503J405T2Kind0Row1316,n41SharedConditionalS10A5L7R503J405T2Kind0Row1317,n41SharedConditionalS10A5L7R503J405T2Kind0Row1320,n41SharedConditionalS10A5L7R503J405T2Kind0Row1321,n41SharedConditionalS10A5L7R503J405T2Kind0Row1323,n41SharedConditionalS10A5L7R503J405T2Kind0Row1324]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_eq : n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51 = erdos1011LPSelectRows (preColourRows 10 7 5 71 21 0 503 405 2) [1306, 1307, 1309, 1310, 1313, 1314, 1316, 1317, 1320, 1321, 1323, 1324] := by
  decide +kernel
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub : ∀ r ∈ n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51, r ∈ n41ConditionalR503Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_eq] at hr
  unfold n41ConditionalR503Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1306_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1306 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1306_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1307_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1307 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1307_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1309_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1309 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1309_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1310_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1310 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1310_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1313_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1313 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1313_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1314_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1314 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1314_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1316_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1316 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1316_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1317_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1317 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1317_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1320_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1320 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1320_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1321_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1321 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1321_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1323_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1323 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1323_sub
theorem n41SharedConditionalS10A5L7R503J405T2Kind0Row1324_sub : n41SharedConditionalS10A5L7R503J405T2Kind0Row1324 ∈ n41ConditionalR503Rows := by
  apply n41SharedConditionalS10A5L7R503J405T2Kind0Chunk51_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L7R503J405T2Kind0Row1324_sub
end ProofLab.Erdos1011N41
