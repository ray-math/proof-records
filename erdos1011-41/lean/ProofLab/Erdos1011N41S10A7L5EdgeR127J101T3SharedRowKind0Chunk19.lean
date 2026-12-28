import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1699 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1725 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1726 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1727 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1763 : Erdos1011Row := ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1764 : Erdos1011Row := ⟨[(19, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1772 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1773 : Erdos1011Row := ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1778 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1779 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1780 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A7L5EdgeR127J101T3Kind0Row1782 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19 : List Erdos1011Row := [n41SharedS10A7L5EdgeR127J101T3Kind0Row1699,n41SharedS10A7L5EdgeR127J101T3Kind0Row1725,n41SharedS10A7L5EdgeR127J101T3Kind0Row1726,n41SharedS10A7L5EdgeR127J101T3Kind0Row1727,n41SharedS10A7L5EdgeR127J101T3Kind0Row1763,n41SharedS10A7L5EdgeR127J101T3Kind0Row1764,n41SharedS10A7L5EdgeR127J101T3Kind0Row1772,n41SharedS10A7L5EdgeR127J101T3Kind0Row1773,n41SharedS10A7L5EdgeR127J101T3Kind0Row1778,n41SharedS10A7L5EdgeR127J101T3Kind0Row1779,n41SharedS10A7L5EdgeR127J101T3Kind0Row1780,n41SharedS10A7L5EdgeR127J101T3Kind0Row1782]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_eq : n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 127 101 3) [1699, 1725, 1726, 1727, 1763, 1764, 1772, 1773, 1778, 1779, 1780, 1782] := by
  decide +kernel
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub : ∀ r ∈ n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19, r ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  intro r hr
  rw [n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1699_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1699 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1699_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1725_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1725 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1725_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1726_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1726 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1726_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1727_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1727 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1727_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1763_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1763 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1763_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1764_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1764 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1764_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1772_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1772 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1772_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1773_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1773 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1773_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1778_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1778 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1778_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1779_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1779 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1779_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1780_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1780 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1780_sub
theorem n41SharedS10A7L5EdgeR127J101T3Kind0Row1782_sub : n41SharedS10A7L5EdgeR127J101T3Kind0Row1782 ∈ erdos1011LPRows 10 5 7 71 15 1 127 101 3 := by
  apply n41SharedS10A7L5EdgeR127J101T3Kind0Chunk19_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A7L5EdgeR127J101T3Kind0Row1782_sub
end ProofLab.Erdos1011N41
