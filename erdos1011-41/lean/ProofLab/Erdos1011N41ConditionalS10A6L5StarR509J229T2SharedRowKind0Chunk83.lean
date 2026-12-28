import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR509J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2855 : Erdos1011Row := ⟨[(6, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2856 : Erdos1011Row := ⟨[(7, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2857 : Erdos1011Row := ⟨[(25, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2858 : Erdos1011Row := ⟨[(26, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2859 : Erdos1011Row := ⟨[(27, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2860 : Erdos1011Row := ⟨[(56, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2861 : Erdos1011Row := ⟨[(57, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2862 : Erdos1011Row := ⟨[(67, (1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2863 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2855,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2856,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2857,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2858,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2859,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2860,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2861,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2862,n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2863]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_eq : n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 2) [2855, 2856, 2857, 2858, 2859, 2860, 2861, 2862, 2863] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83, r ∈ n41ConditionalR509E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_eq] at hr
  unfold n41ConditionalR509E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2855_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2855 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2855_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2856_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2856 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2856_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2857_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2857 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2857_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2858_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2858 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2858_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2859_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2859 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2859_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2860_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2860 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2860_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2861_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2861 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2861_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2862_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2862 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2862_sub
theorem n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2863_sub : n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2863 ∈ n41ConditionalR509E15Rows := by
  apply n41SharedConditionalS10A6L5StarR509J229T2Kind0Chunk83_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR509J229T2Kind0Row2863_sub
end ProofLab.Erdos1011N41
