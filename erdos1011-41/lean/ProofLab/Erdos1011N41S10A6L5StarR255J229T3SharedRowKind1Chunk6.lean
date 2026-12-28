import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row101 : Erdos1011Row := ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row102 : Erdos1011Row := ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row103 : Erdos1011Row := ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row104 : Erdos1011Row := ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row105 : Erdos1011Row := ⟨[(1676, (1 : Int)), (652, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row106 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row107 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row108 : Erdos1011Row := ⟨[(1684, (1 : Int)), (660, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row109 : Erdos1011Row := ⟨[(1686, (1 : Int)), (662, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row110 : Erdos1011Row := ⟨[(1688, (1 : Int)), (664, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row112 : Erdos1011Row := ⟨[(1701, (1 : Int)), (677, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row113 : Erdos1011Row := ⟨[(1702, (1 : Int)), (678, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk6 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row101,n41SharedS10A6L5StarR255J229T3Kind1Row102,n41SharedS10A6L5StarR255J229T3Kind1Row103,n41SharedS10A6L5StarR255J229T3Kind1Row104,n41SharedS10A6L5StarR255J229T3Kind1Row105,n41SharedS10A6L5StarR255J229T3Kind1Row106,n41SharedS10A6L5StarR255J229T3Kind1Row107,n41SharedS10A6L5StarR255J229T3Kind1Row108,n41SharedS10A6L5StarR255J229T3Kind1Row109,n41SharedS10A6L5StarR255J229T3Kind1Row110,n41SharedS10A6L5StarR255J229T3Kind1Row112,n41SharedS10A6L5StarR255J229T3Kind1Row113]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk6_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk6 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [101, 102, 103, 104, 105, 106, 107, 108, 109, 110, 112, 113] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk6, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk6_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row101_sub : n41SharedS10A6L5StarR255J229T3Kind1Row101 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row101_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row102_sub : n41SharedS10A6L5StarR255J229T3Kind1Row102 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row102_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row103_sub : n41SharedS10A6L5StarR255J229T3Kind1Row103 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row103_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row104_sub : n41SharedS10A6L5StarR255J229T3Kind1Row104 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row104_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row105_sub : n41SharedS10A6L5StarR255J229T3Kind1Row105 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row105_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row106_sub : n41SharedS10A6L5StarR255J229T3Kind1Row106 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row106_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row107_sub : n41SharedS10A6L5StarR255J229T3Kind1Row107 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row107_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row108_sub : n41SharedS10A6L5StarR255J229T3Kind1Row108 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row108_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row109_sub : n41SharedS10A6L5StarR255J229T3Kind1Row109 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row109_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row110_sub : n41SharedS10A6L5StarR255J229T3Kind1Row110 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row110_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row112_sub : n41SharedS10A6L5StarR255J229T3Kind1Row112 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row112_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row113_sub : n41SharedS10A6L5StarR255J229T3Kind1Row113 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row113_sub
end ProofLab.Erdos1011N41
