import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind0Row1710 : Erdos1011Row := ⟨[(16, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1711 : Erdos1011Row := ⟨[(17, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1713 : Erdos1011Row := ⟨[(35, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1714 : Erdos1011Row := ⟨[(36, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1715 : Erdos1011Row := ⟨[(37, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1721 : Erdos1011Row := ⟨[(69, (1 : Int)), (846, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1724 : Erdos1011Row := ⟨[(45, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1725 : Erdos1011Row := ⟨[(46, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1726 : Erdos1011Row := ⟨[(47, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1730 : Erdos1011Row := ⟨[(59, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1732 : Erdos1011Row := ⟨[(69, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind0Row1733 : Erdos1011Row := ⟨[(79, (1 : Int)), (852, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind0Chunk60 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind0Row1710,n41SharedS10A6L5StarR255J229T3Kind0Row1711,n41SharedS10A6L5StarR255J229T3Kind0Row1713,n41SharedS10A6L5StarR255J229T3Kind0Row1714,n41SharedS10A6L5StarR255J229T3Kind0Row1715,n41SharedS10A6L5StarR255J229T3Kind0Row1721,n41SharedS10A6L5StarR255J229T3Kind0Row1724,n41SharedS10A6L5StarR255J229T3Kind0Row1725,n41SharedS10A6L5StarR255J229T3Kind0Row1726,n41SharedS10A6L5StarR255J229T3Kind0Row1730,n41SharedS10A6L5StarR255J229T3Kind0Row1732,n41SharedS10A6L5StarR255J229T3Kind0Row1733]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk60_eq : n41SharedS10A6L5StarR255J229T3Kind0Chunk60 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 3) [1710, 1711, 1713, 1714, 1715, 1721, 1724, 1725, 1726, 1730, 1732, 1733] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind0Chunk60, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind0Chunk60_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1710_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1710 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1710_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1711_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1711 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1711_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1713_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1713 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1713_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1714_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1714 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1714_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1715_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1715 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1715_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1721_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1721 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1721_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1724_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1724 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1724_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1725_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1725 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1725_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1726_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1726 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1726_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1730_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1730 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1730_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1732_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1732 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1732_sub
theorem n41SharedS10A6L5StarR255J229T3Kind0Row1733_sub : n41SharedS10A6L5StarR255J229T3Kind0Row1733 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind0Chunk60_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind0Row1733_sub
end ProofLab.Erdos1011N41
