import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row733 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row734 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row736 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row737 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row741 : Erdos1011Row := ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row746 : Erdos1011Row := ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row747 : Erdos1011Row := ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row748 : Erdos1011Row := ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row749 : Erdos1011Row := ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row751 : Erdos1011Row := ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row752 : Erdos1011Row := ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row756 : Erdos1011Row := ⟨[(7, (1 : Int)), (485, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk28 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row733,n41SharedS10A6L5StarR127J101T3Kind0Row734,n41SharedS10A6L5StarR127J101T3Kind0Row736,n41SharedS10A6L5StarR127J101T3Kind0Row737,n41SharedS10A6L5StarR127J101T3Kind0Row741,n41SharedS10A6L5StarR127J101T3Kind0Row746,n41SharedS10A6L5StarR127J101T3Kind0Row747,n41SharedS10A6L5StarR127J101T3Kind0Row748,n41SharedS10A6L5StarR127J101T3Kind0Row749,n41SharedS10A6L5StarR127J101T3Kind0Row751,n41SharedS10A6L5StarR127J101T3Kind0Row752,n41SharedS10A6L5StarR127J101T3Kind0Row756]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk28_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk28 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [733, 734, 736, 737, 741, 746, 747, 748, 749, 751, 752, 756] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk28, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk28_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row733_sub : n41SharedS10A6L5StarR127J101T3Kind0Row733 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row733_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row734_sub : n41SharedS10A6L5StarR127J101T3Kind0Row734 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row734_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row736_sub : n41SharedS10A6L5StarR127J101T3Kind0Row736 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row736_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row737_sub : n41SharedS10A6L5StarR127J101T3Kind0Row737 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row737_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row741_sub : n41SharedS10A6L5StarR127J101T3Kind0Row741 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row741_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row746_sub : n41SharedS10A6L5StarR127J101T3Kind0Row746 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row746_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row747_sub : n41SharedS10A6L5StarR127J101T3Kind0Row747 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row747_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row748_sub : n41SharedS10A6L5StarR127J101T3Kind0Row748 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row748_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row749_sub : n41SharedS10A6L5StarR127J101T3Kind0Row749 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row749_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row751_sub : n41SharedS10A6L5StarR127J101T3Kind0Row751 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row751_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row752_sub : n41SharedS10A6L5StarR127J101T3Kind0Row752 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row752_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row756_sub : n41SharedS10A6L5StarR127J101T3Kind0Row756 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk28_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row756_sub
end ProofLab.Erdos1011N41
