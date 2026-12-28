import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR509J229T3Kind0Row1709 : Erdos1011Row := ⟨[(15, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1710 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1711 : Erdos1011Row := ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1713 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1715 : Erdos1011Row := ⟨[(37, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1724 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1726 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1738 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR509J229T3Kind0Row1740 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR509J229T3Kind0Chunk46 : List Erdos1011Row := [n41SharedS10A6L5StarR509J229T3Kind0Row1709,n41SharedS10A6L5StarR509J229T3Kind0Row1710,n41SharedS10A6L5StarR509J229T3Kind0Row1711,n41SharedS10A6L5StarR509J229T3Kind0Row1713,n41SharedS10A6L5StarR509J229T3Kind0Row1715,n41SharedS10A6L5StarR509J229T3Kind0Row1724,n41SharedS10A6L5StarR509J229T3Kind0Row1725,n41SharedS10A6L5StarR509J229T3Kind0Row1726,n41SharedS10A6L5StarR509J229T3Kind0Row1736,n41SharedS10A6L5StarR509J229T3Kind0Row1737,n41SharedS10A6L5StarR509J229T3Kind0Row1738,n41SharedS10A6L5StarR509J229T3Kind0Row1740]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk46_eq : n41SharedS10A6L5StarR509J229T3Kind0Chunk46 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 509 229 3) [1709, 1710, 1711, 1713, 1715, 1724, 1725, 1726, 1736, 1737, 1738, 1740] := by
  decide +kernel
theorem n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub : ∀ r ∈ n41SharedS10A6L5StarR509J229T3Kind0Chunk46, r ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR509J229T3Kind0Chunk46_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1709_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1709 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1709_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1710_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1710 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1710_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1711_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1711 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1711_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1713_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1713 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1713_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1715_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1715 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1715_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1724_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1724 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1724_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1725_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1725 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1725_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1726_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1726 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1726_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1736_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1736 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1736_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1737_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1737 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1737_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1738_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1738 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1738_sub
theorem n41SharedS10A6L5StarR509J229T3Kind0Row1740_sub : n41SharedS10A6L5StarR509J229T3Kind0Row1740 ∈ erdos1011LPRows 10 5 6 71 19 2 509 229 3 := by
  apply n41SharedS10A6L5StarR509J229T3Kind0Chunk46_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR509J229T3Kind0Row1740_sub
end ProofLab.Erdos1011N41
