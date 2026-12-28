import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row141 : Erdos1011Row := ⟨[(1780, (1 : Int)), (756, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row142 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row143 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row144 : Erdos1011Row := ⟨[(1796, (1 : Int)), (772, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row145 : Erdos1011Row := ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row146 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row147 : Erdos1011Row := ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row148 : Erdos1011Row := ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row149 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row150 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row151 : Erdos1011Row := ⟨[(1806, (1 : Int)), (782, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row152 : Erdos1011Row := ⟨[(1812, (1 : Int)), (788, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk9 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row141,n41SharedS10A6L5StarR255J229T3Kind1Row142,n41SharedS10A6L5StarR255J229T3Kind1Row143,n41SharedS10A6L5StarR255J229T3Kind1Row144,n41SharedS10A6L5StarR255J229T3Kind1Row145,n41SharedS10A6L5StarR255J229T3Kind1Row146,n41SharedS10A6L5StarR255J229T3Kind1Row147,n41SharedS10A6L5StarR255J229T3Kind1Row148,n41SharedS10A6L5StarR255J229T3Kind1Row149,n41SharedS10A6L5StarR255J229T3Kind1Row150,n41SharedS10A6L5StarR255J229T3Kind1Row151,n41SharedS10A6L5StarR255J229T3Kind1Row152]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk9_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk9 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [141, 142, 143, 144, 145, 146, 147, 148, 149, 150, 151, 152] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk9, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk9_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row141_sub : n41SharedS10A6L5StarR255J229T3Kind1Row141 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row141_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row142_sub : n41SharedS10A6L5StarR255J229T3Kind1Row142 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row142_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row143_sub : n41SharedS10A6L5StarR255J229T3Kind1Row143 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row143_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row144_sub : n41SharedS10A6L5StarR255J229T3Kind1Row144 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row144_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row145_sub : n41SharedS10A6L5StarR255J229T3Kind1Row145 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row145_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row146_sub : n41SharedS10A6L5StarR255J229T3Kind1Row146 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row146_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row147_sub : n41SharedS10A6L5StarR255J229T3Kind1Row147 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row147_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row148_sub : n41SharedS10A6L5StarR255J229T3Kind1Row148 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row148_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row149_sub : n41SharedS10A6L5StarR255J229T3Kind1Row149 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row149_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row150_sub : n41SharedS10A6L5StarR255J229T3Kind1Row150 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row150_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row151_sub : n41SharedS10A6L5StarR255J229T3Kind1Row151 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row151_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row152_sub : n41SharedS10A6L5StarR255J229T3Kind1Row152 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk9_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row152_sub
end ProofLab.Erdos1011N41
