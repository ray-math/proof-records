import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2085 : Erdos1011Row := ⟨[(36, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2086 : Erdos1011Row := ⟨[(38, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2087 : Erdos1011Row := ⟨[(39, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2090 : Erdos1011Row := ⟨[(59, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2091 : Erdos1011Row := ⟨[(68, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2092 : Erdos1011Row := ⟨[(69, (1 : Int)), (973, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2096 : Erdos1011Row := ⟨[(15, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2097 : Erdos1011Row := ⟨[(16, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2100 : Erdos1011Row := ⟨[(35, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2101 : Erdos1011Row := ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2102 : Erdos1011Row := ⟨[(38, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2103 : Erdos1011Row := ⟨[(39, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2085,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2086,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2087,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2090,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2091,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2092,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2096,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2097,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2100,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2101,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2102,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2103]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [2085, 2086, 2087, 2090, 2091, 2092, 2096, 2097, 2100, 2101, 2102, 2103] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2085_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2085 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2085_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2086_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2086 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2086_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2087_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2087 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2087_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2090_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2090 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2090_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2091_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2091 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2091_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2092_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2092 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2092_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2096_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2096 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2096_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2097_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2097 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2097_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2100_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2100 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2100_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2101_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2101 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2101_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2102_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2102 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2102_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2103_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2103 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk82_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row2103_sub
end ProofLab.Erdos1011N41
