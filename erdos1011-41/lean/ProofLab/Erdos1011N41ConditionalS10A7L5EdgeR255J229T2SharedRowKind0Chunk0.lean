import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row0 : Erdos1011Row := ⟨[(2, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1 : Erdos1011Row := ⟨[(3, (1 : Int)), (13, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row3 : Erdos1011Row := ⟨[(5, (1 : Int)), (15, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row4 : Erdos1011Row := ⟨[(6, (1 : Int)), (16, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row5 : Erdos1011Row := ⟨[(7, (1 : Int)), (17, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row8 : Erdos1011Row := ⟨[(2, (1 : Int)), (3, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row15 : Erdos1011Row := ⟨[(3, (1 : Int)), (4, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row20 : Erdos1011Row := ⟨[(3, (1 : Int)), (9, (1 : Int)), (39, (1 : Int))], none, some (2 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row36 : Erdos1011Row := ⟨[(13, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row38 : Erdos1011Row := ⟨[(15, (1 : Int)), (25, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row39 : Erdos1011Row := ⟨[(16, (1 : Int)), (26, (1 : Int))], none, some (1 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row40 : Erdos1011Row := ⟨[(17, (1 : Int)), (27, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row0,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row3,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row4,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row5,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row8,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row15,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row20,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row36,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row38,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row39,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row40]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [0, 1, 3, 4, 5, 8, 15, 20, 36, 38, 39, 40] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row0_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row0 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row0_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row3_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row3 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row3_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row4_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row4 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row4_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row5_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row5 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row5_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row8_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row8 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row8_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row15_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row15 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row15_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row20_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row20 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row20_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row36_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row36 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row36_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row38_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row38 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row38_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row39_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row39 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row39_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row40_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row40 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk0_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row40_sub
end ProofLab.Erdos1011N41
