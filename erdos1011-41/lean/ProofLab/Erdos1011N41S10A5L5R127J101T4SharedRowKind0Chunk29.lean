import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind0Row744 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row748 : Erdos1011Row := ⟨[(48, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row750 : Erdos1011Row := ⟨[(58, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row751 : Erdos1011Row := ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row756 : Erdos1011Row := ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row757 : Erdos1011Row := ⟨[(45, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row758 : Erdos1011Row := ⟨[(46, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row759 : Erdos1011Row := ⟨[(48, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row761 : Erdos1011Row := ⟨[(58, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row762 : Erdos1011Row := ⟨[(68, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row770 : Erdos1011Row := ⟨[(17, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind0Row771 : Erdos1011Row := ⟨[(18, (1 : Int)), (486, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind0Chunk29 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind0Row744,n41SharedS10A5L5R127J101T4Kind0Row748,n41SharedS10A5L5R127J101T4Kind0Row750,n41SharedS10A5L5R127J101T4Kind0Row751,n41SharedS10A5L5R127J101T4Kind0Row756,n41SharedS10A5L5R127J101T4Kind0Row757,n41SharedS10A5L5R127J101T4Kind0Row758,n41SharedS10A5L5R127J101T4Kind0Row759,n41SharedS10A5L5R127J101T4Kind0Row761,n41SharedS10A5L5R127J101T4Kind0Row762,n41SharedS10A5L5R127J101T4Kind0Row770,n41SharedS10A5L5R127J101T4Kind0Row771]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind0Chunk29_eq : n41SharedS10A5L5R127J101T4Kind0Chunk29 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 4) [744, 748, 750, 751, 756, 757, 758, 759, 761, 762, 770, 771] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind0Chunk29_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind0Chunk29, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind0Chunk29_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind0Row744_sub : n41SharedS10A5L5R127J101T4Kind0Row744 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind0Row744_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row748_sub : n41SharedS10A5L5R127J101T4Kind0Row748 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind0Row748_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row750_sub : n41SharedS10A5L5R127J101T4Kind0Row750 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row750_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row751_sub : n41SharedS10A5L5R127J101T4Kind0Row751 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row751_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row756_sub : n41SharedS10A5L5R127J101T4Kind0Row756 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row756_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row757_sub : n41SharedS10A5L5R127J101T4Kind0Row757 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row757_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row758_sub : n41SharedS10A5L5R127J101T4Kind0Row758 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row758_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row759_sub : n41SharedS10A5L5R127J101T4Kind0Row759 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row759_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row761_sub : n41SharedS10A5L5R127J101T4Kind0Row761 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row761_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row762_sub : n41SharedS10A5L5R127J101T4Kind0Row762 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row762_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row770_sub : n41SharedS10A5L5R127J101T4Kind0Row770 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row770_sub
theorem n41SharedS10A5L5R127J101T4Kind0Row771_sub : n41SharedS10A5L5R127J101T4Kind0Row771 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind0Chunk29_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind0Row771_sub
end ProofLab.Erdos1011N41
