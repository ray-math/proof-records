import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row716 : Erdos1011Row := ⟨[(8, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row717 : Erdos1011Row := ⟨[(35, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row718 : Erdos1011Row := ⟨[(36, (1 : Int)), (461, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row725 : Erdos1011Row := ⟨[(15, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row726 : Erdos1011Row := ⟨[(16, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row728 : Erdos1011Row := ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row729 : Erdos1011Row := ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row736 : Erdos1011Row := ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row737 : Erdos1011Row := ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row743 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row744 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row746 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk18 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row716,n41SharedS10A5L5R253J101T4Kind0Row717,n41SharedS10A5L5R253J101T4Kind0Row718,n41SharedS10A5L5R253J101T4Kind0Row725,n41SharedS10A5L5R253J101T4Kind0Row726,n41SharedS10A5L5R253J101T4Kind0Row728,n41SharedS10A5L5R253J101T4Kind0Row729,n41SharedS10A5L5R253J101T4Kind0Row736,n41SharedS10A5L5R253J101T4Kind0Row737,n41SharedS10A5L5R253J101T4Kind0Row743,n41SharedS10A5L5R253J101T4Kind0Row744,n41SharedS10A5L5R253J101T4Kind0Row746]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk18_eq : n41SharedS10A5L5R253J101T4Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [716, 717, 718, 725, 726, 728, 729, 736, 737, 743, 744, 746] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk18_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk18, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row716_sub : n41SharedS10A5L5R253J101T4Kind0Row716 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row716_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row717_sub : n41SharedS10A5L5R253J101T4Kind0Row717 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row717_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row718_sub : n41SharedS10A5L5R253J101T4Kind0Row718 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row718_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row725_sub : n41SharedS10A5L5R253J101T4Kind0Row725 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row725_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row726_sub : n41SharedS10A5L5R253J101T4Kind0Row726 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row726_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row728_sub : n41SharedS10A5L5R253J101T4Kind0Row728 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row728_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row729_sub : n41SharedS10A5L5R253J101T4Kind0Row729 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row729_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row736_sub : n41SharedS10A5L5R253J101T4Kind0Row736 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row736_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row737_sub : n41SharedS10A5L5R253J101T4Kind0Row737 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row737_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row743_sub : n41SharedS10A5L5R253J101T4Kind0Row743 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row743_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row744_sub : n41SharedS10A5L5R253J101T4Kind0Row744 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row744_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row746_sub : n41SharedS10A5L5R253J101T4Kind0Row746 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row746_sub
end ProofLab.Erdos1011N41
