import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row900 : Erdos1011Row := ⟨[(57, (1 : Int)), (534, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row906 : Erdos1011Row := ⟨[(27, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row909 : Erdos1011Row := ⟨[(47, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row911 : Erdos1011Row := ⟨[(57, (1 : Int)), (536, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row915 : Erdos1011Row := ⟨[(67, (1 : Int)), (548, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row920 : Erdos1011Row := ⟨[(7, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row921 : Erdos1011Row := ⟨[(8, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row922 : Erdos1011Row := ⟨[(67, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row923 : Erdos1011Row := ⟨[(68, (1 : Int)), (549, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row926 : Erdos1011Row := ⟨[(16, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row929 : Erdos1011Row := ⟨[(67, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row934 : Erdos1011Row := ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk22 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row900,n41SharedS10A5L5R253J101T4Kind0Row906,n41SharedS10A5L5R253J101T4Kind0Row909,n41SharedS10A5L5R253J101T4Kind0Row911,n41SharedS10A5L5R253J101T4Kind0Row915,n41SharedS10A5L5R253J101T4Kind0Row920,n41SharedS10A5L5R253J101T4Kind0Row921,n41SharedS10A5L5R253J101T4Kind0Row922,n41SharedS10A5L5R253J101T4Kind0Row923,n41SharedS10A5L5R253J101T4Kind0Row926,n41SharedS10A5L5R253J101T4Kind0Row929,n41SharedS10A5L5R253J101T4Kind0Row934]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk22_eq : n41SharedS10A5L5R253J101T4Kind0Chunk22 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [900, 906, 909, 911, 915, 920, 921, 922, 923, 926, 929, 934] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk22_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk22, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk22_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row900_sub : n41SharedS10A5L5R253J101T4Kind0Row900 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row900_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row906_sub : n41SharedS10A5L5R253J101T4Kind0Row906 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row906_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row909_sub : n41SharedS10A5L5R253J101T4Kind0Row909 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row909_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row911_sub : n41SharedS10A5L5R253J101T4Kind0Row911 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row911_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row915_sub : n41SharedS10A5L5R253J101T4Kind0Row915 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row915_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row920_sub : n41SharedS10A5L5R253J101T4Kind0Row920 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row920_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row921_sub : n41SharedS10A5L5R253J101T4Kind0Row921 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row921_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row922_sub : n41SharedS10A5L5R253J101T4Kind0Row922 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row922_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row923_sub : n41SharedS10A5L5R253J101T4Kind0Row923 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row923_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row926_sub : n41SharedS10A5L5R253J101T4Kind0Row926 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row926_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row929_sub : n41SharedS10A5L5R253J101T4Kind0Row929 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row929_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row934_sub : n41SharedS10A5L5R253J101T4Kind0Row934 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk22_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row934_sub
end ProofLab.Erdos1011N41
