import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T4Kind1Row205 : Erdos1011Row := ⟨[(1860, (1 : Int)), (836, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row206 : Erdos1011Row := ⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row207 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row208 : Erdos1011Row := ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row209 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row210 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row211 : Erdos1011Row := ⟨[(1892, (1 : Int)), (868, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row212 : Erdos1011Row := ⟨[(1893, (1 : Int)), (869, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row214 : Erdos1011Row := ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row215 : Erdos1011Row := ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row217 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T4Kind1Row219 : Erdos1011Row := ⟨[(1908, (1 : Int)), (884, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T4Kind1Chunk13 : List Erdos1011Row := [n41SharedS10A5L5R127J101T4Kind1Row205,n41SharedS10A5L5R127J101T4Kind1Row206,n41SharedS10A5L5R127J101T4Kind1Row207,n41SharedS10A5L5R127J101T4Kind1Row208,n41SharedS10A5L5R127J101T4Kind1Row209,n41SharedS10A5L5R127J101T4Kind1Row210,n41SharedS10A5L5R127J101T4Kind1Row211,n41SharedS10A5L5R127J101T4Kind1Row212,n41SharedS10A5L5R127J101T4Kind1Row214,n41SharedS10A5L5R127J101T4Kind1Row215,n41SharedS10A5L5R127J101T4Kind1Row217,n41SharedS10A5L5R127J101T4Kind1Row219]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T4Kind1Chunk13_eq : n41SharedS10A5L5R127J101T4Kind1Chunk13 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [205, 206, 207, 208, 209, 210, 211, 212, 214, 215, 217, 219] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T4Kind1Chunk13_sub : ∀ r ∈ n41SharedS10A5L5R127J101T4Kind1Chunk13, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T4Kind1Chunk13_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T4Kind1Row205_sub : n41SharedS10A5L5R127J101T4Kind1Row205 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T4Kind1Row205_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row206_sub : n41SharedS10A5L5R127J101T4Kind1Row206 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T4Kind1Row206_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row207_sub : n41SharedS10A5L5R127J101T4Kind1Row207 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row207_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row208_sub : n41SharedS10A5L5R127J101T4Kind1Row208 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row208_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row209_sub : n41SharedS10A5L5R127J101T4Kind1Row209 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row209_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row210_sub : n41SharedS10A5L5R127J101T4Kind1Row210 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row210_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row211_sub : n41SharedS10A5L5R127J101T4Kind1Row211 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row211_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row212_sub : n41SharedS10A5L5R127J101T4Kind1Row212 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row212_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row214_sub : n41SharedS10A5L5R127J101T4Kind1Row214 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row214_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row215_sub : n41SharedS10A5L5R127J101T4Kind1Row215 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row215_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row217_sub : n41SharedS10A5L5R127J101T4Kind1Row217 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row217_sub
theorem n41SharedS10A5L5R127J101T4Kind1Row219_sub : n41SharedS10A5L5R127J101T4Kind1Row219 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 4 := by
  apply n41SharedS10A5L5R127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T4Kind1Row219_sub
end ProofLab.Erdos1011N41
