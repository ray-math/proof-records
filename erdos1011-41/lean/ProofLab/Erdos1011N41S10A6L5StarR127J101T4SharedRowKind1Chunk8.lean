import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row180 : Erdos1011Row := ⟨[(1768, (1 : Int)), (744, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row181 : Erdos1011Row := ⟨[(1769, (1 : Int)), (745, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row183 : Erdos1011Row := ⟨[(1773, (1 : Int)), (749, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row186 : Erdos1011Row := ⟨[(1782, (1 : Int)), (758, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row187 : Erdos1011Row := ⟨[(1784, (1 : Int)), (760, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row188 : Erdos1011Row := ⟨[(1796, (1 : Int)), (772, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row189 : Erdos1011Row := ⟨[(1797, (1 : Int)), (773, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row190 : Erdos1011Row := ⟨[(1798, (1 : Int)), (774, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row191 : Erdos1011Row := ⟨[(1800, (1 : Int)), (776, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row192 : Erdos1011Row := ⟨[(1801, (1 : Int)), (777, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row193 : Erdos1011Row := ⟨[(1804, (1 : Int)), (780, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row194 : Erdos1011Row := ⟨[(1805, (1 : Int)), (781, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk8 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row180,n41SharedS10A6L5StarR127J101T4Kind1Row181,n41SharedS10A6L5StarR127J101T4Kind1Row183,n41SharedS10A6L5StarR127J101T4Kind1Row186,n41SharedS10A6L5StarR127J101T4Kind1Row187,n41SharedS10A6L5StarR127J101T4Kind1Row188,n41SharedS10A6L5StarR127J101T4Kind1Row189,n41SharedS10A6L5StarR127J101T4Kind1Row190,n41SharedS10A6L5StarR127J101T4Kind1Row191,n41SharedS10A6L5StarR127J101T4Kind1Row192,n41SharedS10A6L5StarR127J101T4Kind1Row193,n41SharedS10A6L5StarR127J101T4Kind1Row194]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk8_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk8 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [180, 181, 183, 186, 187, 188, 189, 190, 191, 192, 193, 194] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk8, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk8_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row180_sub : n41SharedS10A6L5StarR127J101T4Kind1Row180 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row180_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row181_sub : n41SharedS10A6L5StarR127J101T4Kind1Row181 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row181_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row183_sub : n41SharedS10A6L5StarR127J101T4Kind1Row183 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row183_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row186_sub : n41SharedS10A6L5StarR127J101T4Kind1Row186 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row186_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row187_sub : n41SharedS10A6L5StarR127J101T4Kind1Row187 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row187_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row188_sub : n41SharedS10A6L5StarR127J101T4Kind1Row188 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row188_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row189_sub : n41SharedS10A6L5StarR127J101T4Kind1Row189 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row189_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row190_sub : n41SharedS10A6L5StarR127J101T4Kind1Row190 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row190_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row191_sub : n41SharedS10A6L5StarR127J101T4Kind1Row191 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row191_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row192_sub : n41SharedS10A6L5StarR127J101T4Kind1Row192 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row192_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row193_sub : n41SharedS10A6L5StarR127J101T4Kind1Row193 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row193_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row194_sub : n41SharedS10A6L5StarR127J101T4Kind1Row194 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk8_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row194_sub
end ProofLab.Erdos1011N41
