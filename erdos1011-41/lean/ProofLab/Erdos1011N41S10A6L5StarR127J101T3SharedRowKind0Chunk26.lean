import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row688 : Erdos1011Row := ⟨[(8, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row691 : Erdos1011Row := ⟨[(28, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row693 : Erdos1011Row := ⟨[(58, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row694 : Erdos1011Row := ⟨[(68, (1 : Int)), (457, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row696 : Erdos1011Row := ⟨[(35, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row697 : Erdos1011Row := ⟨[(36, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row700 : Erdos1011Row := ⟨[(58, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row701 : Erdos1011Row := ⟨[(68, (1 : Int)), (460, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row703 : Erdos1011Row := ⟨[(3, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row706 : Erdos1011Row := ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row707 : Erdos1011Row := ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row708 : Erdos1011Row := ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk26 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row688,n41SharedS10A6L5StarR127J101T3Kind0Row691,n41SharedS10A6L5StarR127J101T3Kind0Row693,n41SharedS10A6L5StarR127J101T3Kind0Row694,n41SharedS10A6L5StarR127J101T3Kind0Row696,n41SharedS10A6L5StarR127J101T3Kind0Row697,n41SharedS10A6L5StarR127J101T3Kind0Row700,n41SharedS10A6L5StarR127J101T3Kind0Row701,n41SharedS10A6L5StarR127J101T3Kind0Row703,n41SharedS10A6L5StarR127J101T3Kind0Row706,n41SharedS10A6L5StarR127J101T3Kind0Row707,n41SharedS10A6L5StarR127J101T3Kind0Row708]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk26_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk26 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [688, 691, 693, 694, 696, 697, 700, 701, 703, 706, 707, 708] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk26, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk26_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row688_sub : n41SharedS10A6L5StarR127J101T3Kind0Row688 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row688_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row691_sub : n41SharedS10A6L5StarR127J101T3Kind0Row691 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row691_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row693_sub : n41SharedS10A6L5StarR127J101T3Kind0Row693 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row693_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row694_sub : n41SharedS10A6L5StarR127J101T3Kind0Row694 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row694_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row696_sub : n41SharedS10A6L5StarR127J101T3Kind0Row696 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row696_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row697_sub : n41SharedS10A6L5StarR127J101T3Kind0Row697 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row697_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row700_sub : n41SharedS10A6L5StarR127J101T3Kind0Row700 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row700_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row701_sub : n41SharedS10A6L5StarR127J101T3Kind0Row701 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row701_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row703_sub : n41SharedS10A6L5StarR127J101T3Kind0Row703 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row703_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row706_sub : n41SharedS10A6L5StarR127J101T3Kind0Row706 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row706_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row707_sub : n41SharedS10A6L5StarR127J101T3Kind0Row707 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row707_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row708_sub : n41SharedS10A6L5StarR127J101T3Kind0Row708 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk26_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row708_sub
end ProofLab.Erdos1011N41
