import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row21 : Erdos1011Row := ⟨[(1430, (1 : Int)), (406, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row22 : Erdos1011Row := ⟨[(1432, (1 : Int)), (408, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row24 : Erdos1011Row := ⟨[(1445, (1 : Int)), (421, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row25 : Erdos1011Row := ⟨[(1446, (1 : Int)), (422, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row27 : Erdos1011Row := ⟨[(1449, (1 : Int)), (425, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row28 : Erdos1011Row := ⟨[(1452, (1 : Int)), (428, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row29 : Erdos1011Row := ⟨[(1453, (1 : Int)), (429, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row30 : Erdos1011Row := ⟨[(1454, (1 : Int)), (430, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row31 : Erdos1011Row := ⟨[(1460, (1 : Int)), (436, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row32 : Erdos1011Row := ⟨[(1462, (1 : Int)), (438, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row33 : Erdos1011Row := ⟨[(1464, (1 : Int)), (440, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row35 : Erdos1011Row := ⟨[(1477, (1 : Int)), (453, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk1 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row21,n41SharedS10A6L5StarR255J229T3Kind1Row22,n41SharedS10A6L5StarR255J229T3Kind1Row24,n41SharedS10A6L5StarR255J229T3Kind1Row25,n41SharedS10A6L5StarR255J229T3Kind1Row27,n41SharedS10A6L5StarR255J229T3Kind1Row28,n41SharedS10A6L5StarR255J229T3Kind1Row29,n41SharedS10A6L5StarR255J229T3Kind1Row30,n41SharedS10A6L5StarR255J229T3Kind1Row31,n41SharedS10A6L5StarR255J229T3Kind1Row32,n41SharedS10A6L5StarR255J229T3Kind1Row33,n41SharedS10A6L5StarR255J229T3Kind1Row35]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk1_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk1 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [21, 22, 24, 25, 27, 28, 29, 30, 31, 32, 33, 35] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk1, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk1_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row21_sub : n41SharedS10A6L5StarR255J229T3Kind1Row21 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row21_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row22_sub : n41SharedS10A6L5StarR255J229T3Kind1Row22 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row22_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row24_sub : n41SharedS10A6L5StarR255J229T3Kind1Row24 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row24_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row25_sub : n41SharedS10A6L5StarR255J229T3Kind1Row25 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row25_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row27_sub : n41SharedS10A6L5StarR255J229T3Kind1Row27 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row27_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row28_sub : n41SharedS10A6L5StarR255J229T3Kind1Row28 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row28_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row29_sub : n41SharedS10A6L5StarR255J229T3Kind1Row29 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row29_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row30_sub : n41SharedS10A6L5StarR255J229T3Kind1Row30 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row30_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row31_sub : n41SharedS10A6L5StarR255J229T3Kind1Row31 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row31_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row32_sub : n41SharedS10A6L5StarR255J229T3Kind1Row32 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row32_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row33_sub : n41SharedS10A6L5StarR255J229T3Kind1Row33 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row33_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row35_sub : n41SharedS10A6L5StarR255J229T3Kind1Row35 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk1_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row35_sub
end ProofLab.Erdos1011N41
