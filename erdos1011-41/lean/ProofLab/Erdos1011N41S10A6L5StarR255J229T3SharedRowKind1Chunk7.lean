import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row115 : Erdos1011Row := ⟨[(1705, (1 : Int)), (681, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row116 : Erdos1011Row := ⟨[(1708, (1 : Int)), (684, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row117 : Erdos1011Row := ⟨[(1709, (1 : Int)), (685, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row118 : Erdos1011Row := ⟨[(1710, (1 : Int)), (686, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row119 : Erdos1011Row := ⟨[(1716, (1 : Int)), (692, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row120 : Erdos1011Row := ⟨[(1718, (1 : Int)), (694, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row121 : Erdos1011Row := ⟨[(1720, (1 : Int)), (696, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row122 : Erdos1011Row := ⟨[(1732, (1 : Int)), (708, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row123 : Erdos1011Row := ⟨[(1733, (1 : Int)), (709, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row124 : Erdos1011Row := ⟨[(1734, (1 : Int)), (710, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row125 : Erdos1011Row := ⟨[(1736, (1 : Int)), (712, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row126 : Erdos1011Row := ⟨[(1737, (1 : Int)), (713, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row115,n41SharedS10A6L5StarR255J229T3Kind1Row116,n41SharedS10A6L5StarR255J229T3Kind1Row117,n41SharedS10A6L5StarR255J229T3Kind1Row118,n41SharedS10A6L5StarR255J229T3Kind1Row119,n41SharedS10A6L5StarR255J229T3Kind1Row120,n41SharedS10A6L5StarR255J229T3Kind1Row121,n41SharedS10A6L5StarR255J229T3Kind1Row122,n41SharedS10A6L5StarR255J229T3Kind1Row123,n41SharedS10A6L5StarR255J229T3Kind1Row124,n41SharedS10A6L5StarR255J229T3Kind1Row125,n41SharedS10A6L5StarR255J229T3Kind1Row126]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk7_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk7 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [115, 116, 117, 118, 119, 120, 121, 122, 123, 124, 125, 126] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk7_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row115_sub : n41SharedS10A6L5StarR255J229T3Kind1Row115 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row115_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row116_sub : n41SharedS10A6L5StarR255J229T3Kind1Row116 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row116_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row117_sub : n41SharedS10A6L5StarR255J229T3Kind1Row117 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row117_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row118_sub : n41SharedS10A6L5StarR255J229T3Kind1Row118 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row118_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row119_sub : n41SharedS10A6L5StarR255J229T3Kind1Row119 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row119_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row120_sub : n41SharedS10A6L5StarR255J229T3Kind1Row120 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row120_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row121_sub : n41SharedS10A6L5StarR255J229T3Kind1Row121 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row121_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row122_sub : n41SharedS10A6L5StarR255J229T3Kind1Row122 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row122_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row123_sub : n41SharedS10A6L5StarR255J229T3Kind1Row123 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row123_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row124_sub : n41SharedS10A6L5StarR255J229T3Kind1Row124 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row124_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row125_sub : n41SharedS10A6L5StarR255J229T3Kind1Row125 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row125_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row126_sub : n41SharedS10A6L5StarR255J229T3Kind1Row126 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row126_sub
end ProofLab.Erdos1011N41
