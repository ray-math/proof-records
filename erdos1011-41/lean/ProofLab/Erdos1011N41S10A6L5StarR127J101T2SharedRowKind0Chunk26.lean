import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row694 : Erdos1011Row := ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row696 : Erdos1011Row := ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row697 : Erdos1011Row := ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row700 : Erdos1011Row := ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row701 : Erdos1011Row := ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row703 : Erdos1011Row := ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row707 : Erdos1011Row := ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row708 : Erdos1011Row := ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row711 : Erdos1011Row := ⟨[(58, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row712 : Erdos1011Row := ⟨[(68, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row715 : Erdos1011Row := ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row716 : Erdos1011Row := ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row694,n41SharedS10A6L5StarR127J101T2Kind0Row696,n41SharedS10A6L5StarR127J101T2Kind0Row697,n41SharedS10A6L5StarR127J101T2Kind0Row700,n41SharedS10A6L5StarR127J101T2Kind0Row701,n41SharedS10A6L5StarR127J101T2Kind0Row703,n41SharedS10A6L5StarR127J101T2Kind0Row707,n41SharedS10A6L5StarR127J101T2Kind0Row708,n41SharedS10A6L5StarR127J101T2Kind0Row711,n41SharedS10A6L5StarR127J101T2Kind0Row712,n41SharedS10A6L5StarR127J101T2Kind0Row715,n41SharedS10A6L5StarR127J101T2Kind0Row716]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk26_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [694, 696, 697, 700, 701, 703, 707, 708, 711, 712, 715, 716] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk26, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row694_sub : n41SharedS10A6L5StarR127J101T2Kind0Row694 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row694_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row696_sub : n41SharedS10A6L5StarR127J101T2Kind0Row696 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row696_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row697_sub : n41SharedS10A6L5StarR127J101T2Kind0Row697 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row697_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row700_sub : n41SharedS10A6L5StarR127J101T2Kind0Row700 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row700_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row701_sub : n41SharedS10A6L5StarR127J101T2Kind0Row701 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row701_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row703_sub : n41SharedS10A6L5StarR127J101T2Kind0Row703 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row703_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row707_sub : n41SharedS10A6L5StarR127J101T2Kind0Row707 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row707_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row708_sub : n41SharedS10A6L5StarR127J101T2Kind0Row708 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row708_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row711_sub : n41SharedS10A6L5StarR127J101T2Kind0Row711 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row711_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row712_sub : n41SharedS10A6L5StarR127J101T2Kind0Row712 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row712_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row715_sub : n41SharedS10A6L5StarR127J101T2Kind0Row715 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row715_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row716_sub : n41SharedS10A6L5StarR127J101T2Kind0Row716 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row716_sub
end ProofLab.Erdos1011N41
