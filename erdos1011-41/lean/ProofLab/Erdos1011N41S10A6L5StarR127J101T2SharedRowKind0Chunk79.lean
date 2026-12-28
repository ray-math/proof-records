import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row1721 : Erdos1011Row := ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1724 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1726 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1727 : Erdos1011Row := ⟨[(49, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1729 : Erdos1011Row := ⟨[(57, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1730 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1731 : Erdos1011Row := ⟨[(67, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1732 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1735 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk79 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row1721,n41SharedS10A6L5StarR127J101T2Kind0Row1724,n41SharedS10A6L5StarR127J101T2Kind0Row1725,n41SharedS10A6L5StarR127J101T2Kind0Row1726,n41SharedS10A6L5StarR127J101T2Kind0Row1727,n41SharedS10A6L5StarR127J101T2Kind0Row1729,n41SharedS10A6L5StarR127J101T2Kind0Row1730,n41SharedS10A6L5StarR127J101T2Kind0Row1731,n41SharedS10A6L5StarR127J101T2Kind0Row1732,n41SharedS10A6L5StarR127J101T2Kind0Row1735,n41SharedS10A6L5StarR127J101T2Kind0Row1736,n41SharedS10A6L5StarR127J101T2Kind0Row1737]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk79_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk79 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [1721, 1724, 1725, 1726, 1727, 1729, 1730, 1731, 1732, 1735, 1736, 1737] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk79, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk79_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1721_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1721 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1721_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1724_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1724 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1724_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1725_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1725 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1725_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1726_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1726 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1726_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1727_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1727 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1727_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1729_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1729 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1729_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1730_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1730 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1730_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1731_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1731 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1731_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1732_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1732 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1732_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1735_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1735 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1735_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1736_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1736 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1736_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row1737_sub : n41SharedS10A6L5StarR127J101T2Kind0Row1737 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk79_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row1737_sub
end ProofLab.Erdos1011N41
