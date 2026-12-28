import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row170 : Erdos1011Row := ⟨[(14, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row171 : Erdos1011Row := ⟨[(15, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row172 : Erdos1011Row := ⟨[(45, (1 : Int)), (150, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row176 : Erdos1011Row := ⟨[(45, (1 : Int)), (152, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row191 : Erdos1011Row := ⟨[(3, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row193 : Erdos1011Row := ⟨[(36, (1 : Int)), (173, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row196 : Erdos1011Row := ⟨[(16, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row197 : Erdos1011Row := ⟨[(36, (1 : Int)), (174, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row201 : Erdos1011Row := ⟨[(14, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row202 : Erdos1011Row := ⟨[(16, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row203 : Erdos1011Row := ⟨[(46, (1 : Int)), (182, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row207 : Erdos1011Row := ⟨[(46, (1 : Int)), (184, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row170,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row171,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row172,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row176,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row191,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row193,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row196,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row197,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row201,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row202,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row203,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row207]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [170, 171, 172, 176, 191, 193, 196, 197, 201, 202, 203, 207] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row170_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row170 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row170_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row171_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row171 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row171_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row172_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row172 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row172_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row176_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row176 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row176_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row191_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row191 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row191_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row193_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row193 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row193_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row196_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row196 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row196_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row197_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row197 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row197_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row201_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row201 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row201_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row202_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row202 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row202_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row203_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row203 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row203_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row207_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row207 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk3_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row207_sub
end ProofLab.Erdos1011N41
