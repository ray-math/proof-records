import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row127 : Erdos1011Row := ⟨[(1740, (1 : Int)), (716, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row128 : Erdos1011Row := ⟨[(1741, (1 : Int)), (717, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row129 : Erdos1011Row := ⟨[(1742, (1 : Int)), (718, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row130 : Erdos1011Row := ⟨[(1748, (1 : Int)), (724, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row131 : Erdos1011Row := ⟨[(1750, (1 : Int)), (726, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row132 : Erdos1011Row := ⟨[(1752, (1 : Int)), (728, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row134 : Erdos1011Row := ⟨[(1765, (1 : Int)), (741, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row135 : Erdos1011Row := ⟨[(1766, (1 : Int)), (742, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row137 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row138 : Erdos1011Row := ⟨[(1772, (1 : Int)), (748, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row139 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row140 : Erdos1011Row := ⟨[(1774, (1 : Int)), (750, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk8 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row127,n41SharedS10A6L5StarR255J229T3Kind1Row128,n41SharedS10A6L5StarR255J229T3Kind1Row129,n41SharedS10A6L5StarR255J229T3Kind1Row130,n41SharedS10A6L5StarR255J229T3Kind1Row131,n41SharedS10A6L5StarR255J229T3Kind1Row132,n41SharedS10A6L5StarR255J229T3Kind1Row134,n41SharedS10A6L5StarR255J229T3Kind1Row135,n41SharedS10A6L5StarR255J229T3Kind1Row137,n41SharedS10A6L5StarR255J229T3Kind1Row138,n41SharedS10A6L5StarR255J229T3Kind1Row139,n41SharedS10A6L5StarR255J229T3Kind1Row140]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk8_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk8 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [127, 128, 129, 130, 131, 132, 134, 135, 137, 138, 139, 140] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk8, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk8_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row127_sub : n41SharedS10A6L5StarR255J229T3Kind1Row127 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row127_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row128_sub : n41SharedS10A6L5StarR255J229T3Kind1Row128 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row128_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row129_sub : n41SharedS10A6L5StarR255J229T3Kind1Row129 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row129_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row130_sub : n41SharedS10A6L5StarR255J229T3Kind1Row130 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row130_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row131_sub : n41SharedS10A6L5StarR255J229T3Kind1Row131 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row131_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row132_sub : n41SharedS10A6L5StarR255J229T3Kind1Row132 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row132_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row134_sub : n41SharedS10A6L5StarR255J229T3Kind1Row134 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row134_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row135_sub : n41SharedS10A6L5StarR255J229T3Kind1Row135 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row135_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row137_sub : n41SharedS10A6L5StarR255J229T3Kind1Row137 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row137_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row138_sub : n41SharedS10A6L5StarR255J229T3Kind1Row138 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row138_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row139_sub : n41SharedS10A6L5StarR255J229T3Kind1Row139 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row139_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row140_sub : n41SharedS10A6L5StarR255J229T3Kind1Row140 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row140_sub
end ProofLab.Erdos1011N41
