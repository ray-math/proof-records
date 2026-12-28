import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row972 : Erdos1011Row := ⟨[(47, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row973 : Erdos1011Row := ⟨[(48, (1 : Int)), (566, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row982 : Erdos1011Row := ⟨[(46, (1 : Int)), (568, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1007 : Erdos1011Row := ⟨[(15, (1 : Int)), (582, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1033 : Erdos1011Row := ⟨[(8, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1035 : Erdos1011Row := ⟨[(26, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1037 : Erdos1011Row := ⟨[(28, (1 : Int)), (585, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1046 : Erdos1011Row := ⟨[(36, (1 : Int)), (588, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1056 : Erdos1011Row := ⟨[(3, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1061 : Erdos1011Row := ⟨[(35, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1062 : Erdos1011Row := ⟨[(36, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1063 : Erdos1011Row := ⟨[(37, (1 : Int)), (589, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row972,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row973,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row982,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1007,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1033,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1035,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1037,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1046,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1056,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1061,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1062,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1063]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [972, 973, 982, 1007, 1033, 1035, 1037, 1046, 1056, 1061, 1062, 1063] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row972_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row972 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row972_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row973_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row973 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row973_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row982_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row982 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row982_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1007_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1007 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1007_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1033_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1033 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1033_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1035_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1035 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1035_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1037_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1037 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1037_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1046_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1046 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1046_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1056_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1056 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1056_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1061_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1061 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1061_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1062_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1062 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1062_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1063_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1063 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk20_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row1063_sub
end ProofLab.Erdos1011N41
