import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row132 : Erdos1011Row := ⟨[(1624, (1 : Int)), (600, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row137 : Erdos1011Row := ⟨[(1641, (1 : Int)), (617, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row139 : Erdos1011Row := ⟨[(1645, (1 : Int)), (621, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row142 : Erdos1011Row := ⟨[(1654, (1 : Int)), (630, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row143 : Erdos1011Row := ⟨[(1656, (1 : Int)), (632, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row145 : Erdos1011Row := ⟨[(1669, (1 : Int)), (645, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row146 : Erdos1011Row := ⟨[(1670, (1 : Int)), (646, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row147 : Erdos1011Row := ⟨[(1672, (1 : Int)), (648, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row148 : Erdos1011Row := ⟨[(1673, (1 : Int)), (649, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row149 : Erdos1011Row := ⟨[(1676, (1 : Int)), (652, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row150 : Erdos1011Row := ⟨[(1677, (1 : Int)), (653, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row151 : Erdos1011Row := ⟨[(1678, (1 : Int)), (654, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk5 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row132,n41SharedS10A6L5StarR127J101T4Kind1Row137,n41SharedS10A6L5StarR127J101T4Kind1Row139,n41SharedS10A6L5StarR127J101T4Kind1Row142,n41SharedS10A6L5StarR127J101T4Kind1Row143,n41SharedS10A6L5StarR127J101T4Kind1Row145,n41SharedS10A6L5StarR127J101T4Kind1Row146,n41SharedS10A6L5StarR127J101T4Kind1Row147,n41SharedS10A6L5StarR127J101T4Kind1Row148,n41SharedS10A6L5StarR127J101T4Kind1Row149,n41SharedS10A6L5StarR127J101T4Kind1Row150,n41SharedS10A6L5StarR127J101T4Kind1Row151]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk5_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk5 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [132, 137, 139, 142, 143, 145, 146, 147, 148, 149, 150, 151] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk5, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk5_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row132_sub : n41SharedS10A6L5StarR127J101T4Kind1Row132 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row132_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row137_sub : n41SharedS10A6L5StarR127J101T4Kind1Row137 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row137_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row139_sub : n41SharedS10A6L5StarR127J101T4Kind1Row139 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row139_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row142_sub : n41SharedS10A6L5StarR127J101T4Kind1Row142 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row142_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row143_sub : n41SharedS10A6L5StarR127J101T4Kind1Row143 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row143_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row145_sub : n41SharedS10A6L5StarR127J101T4Kind1Row145 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row145_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row146_sub : n41SharedS10A6L5StarR127J101T4Kind1Row146 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row146_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row147_sub : n41SharedS10A6L5StarR127J101T4Kind1Row147 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row147_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row148_sub : n41SharedS10A6L5StarR127J101T4Kind1Row148 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row148_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row149_sub : n41SharedS10A6L5StarR127J101T4Kind1Row149 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row149_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row150_sub : n41SharedS10A6L5StarR127J101T4Kind1Row150 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row150_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row151_sub : n41SharedS10A6L5StarR127J101T4Kind1Row151 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk5_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row151_sub
end ProofLab.Erdos1011N41
