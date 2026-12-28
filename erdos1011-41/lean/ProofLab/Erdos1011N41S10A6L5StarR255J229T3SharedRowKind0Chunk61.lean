import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1735 : Erdos1011Row := ⟨[(14, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1736 : Erdos1011Row := ⟨[(15, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1737 : Erdos1011Row := ⟨[(16, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1738 : Erdos1011Row := ⟨[(17, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1740 : Erdos1011Row := ⟨[(45, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1741 : Erdos1011Row := ⟨[(46, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1742 : Erdos1011Row := ⟨[(47, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1746 : Erdos1011Row := ⟨[(59, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1748 : Erdos1011Row := ⟨[(69, (1 : Int)), (854, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1755 : Erdos1011Row := ⟨[(29, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1756 : Erdos1011Row := ⟨[(45, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1757 : Erdos1011Row := ⟨[(46, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk61 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1735,n41SharedS10A6L5StarR255J229T3Kind0Row1736,n41SharedS10A6L5StarR255J229T3Kind0Row1737,n41SharedS10A6L5StarR255J229T3Kind0Row1738,n41SharedS10A6L5StarR255J229T3Kind0Row1740,n41SharedS10A6L5StarR255J229T3Kind0Row1741,n41SharedS10A6L5StarR255J229T3Kind0Row1742,n41SharedS10A6L5StarR255J229T3Kind0Row1746,n41SharedS10A6L5StarR255J229T3Kind0Row1748,n41SharedS10A6L5StarR255J229T3Kind0Row1755,n41SharedS10A6L5StarR255J229T3Kind0Row1756,n41SharedS10A6L5StarR255J229T3Kind0Row1757]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk61_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk61 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1735, 1736, 1737, 1738, 1740, 1741, 1742, 1746, 1748, 1755, 1756, 1757] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk61, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk61_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1735_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1735 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1735_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1736_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1736 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1736_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1737_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1737 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1737_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1738_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1738 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1738_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1740_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1740 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1740_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1741_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1741 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1741_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1742_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1742 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1742_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1746_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1746 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1746_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1748_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1748 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1748_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1755_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1755 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1755_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1756_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1756 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1756_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1757_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1757 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk61_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1757_sub
end ProofLab.Erdos1011N41
