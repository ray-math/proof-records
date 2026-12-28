import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind1Row251 : Erdos1011Row := ⟨[(1972, (1 : Int)), (948, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row252 : Erdos1011Row := ⟨[(1974, (1 : Int)), (950, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row253 : Erdos1011Row := ⟨[(1976, (1 : Int)), (952, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row254 : Erdos1011Row := ⟨[(1988, (1 : Int)), (964, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row255 : Erdos1011Row := ⟨[(1989, (1 : Int)), (965, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row256 : Erdos1011Row := ⟨[(1990, (1 : Int)), (966, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row257 : Erdos1011Row := ⟨[(1992, (1 : Int)), (968, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row258 : Erdos1011Row := ⟨[(1993, (1 : Int)), (969, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row259 : Erdos1011Row := ⟨[(1996, (1 : Int)), (972, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row260 : Erdos1011Row := ⟨[(1997, (1 : Int)), (973, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row261 : Erdos1011Row := ⟨[(1998, (1 : Int)), (974, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind1Row262 : Erdos1011Row := ⟨[(2004, (1 : Int)), (980, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind1Chunk13 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind1Row251,n41SharedS10A6L5StarR127J101T4Kind1Row252,n41SharedS10A6L5StarR127J101T4Kind1Row253,n41SharedS10A6L5StarR127J101T4Kind1Row254,n41SharedS10A6L5StarR127J101T4Kind1Row255,n41SharedS10A6L5StarR127J101T4Kind1Row256,n41SharedS10A6L5StarR127J101T4Kind1Row257,n41SharedS10A6L5StarR127J101T4Kind1Row258,n41SharedS10A6L5StarR127J101T4Kind1Row259,n41SharedS10A6L5StarR127J101T4Kind1Row260,n41SharedS10A6L5StarR127J101T4Kind1Row261,n41SharedS10A6L5StarR127J101T4Kind1Row262]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk13_eq : n41SharedS10A6L5StarR127J101T4Kind1Chunk13 = erdos1011LPSelectRows (coverPreRows 10 5 127 4 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 127)) [251, 252, 253, 254, 255, 256, 257, 258, 259, 260, 261, 262] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind1Chunk13, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind1Chunk13_eq] at hr
  apply cover_into_rows (k := 2)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind1Row251_sub : n41SharedS10A6L5StarR127J101T4Kind1Row251 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row251_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row252_sub : n41SharedS10A6L5StarR127J101T4Kind1Row252 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row252_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row253_sub : n41SharedS10A6L5StarR127J101T4Kind1Row253 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row253_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row254_sub : n41SharedS10A6L5StarR127J101T4Kind1Row254 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row254_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row255_sub : n41SharedS10A6L5StarR127J101T4Kind1Row255 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row255_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row256_sub : n41SharedS10A6L5StarR127J101T4Kind1Row256 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row256_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row257_sub : n41SharedS10A6L5StarR127J101T4Kind1Row257 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row257_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row258_sub : n41SharedS10A6L5StarR127J101T4Kind1Row258 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row258_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row259_sub : n41SharedS10A6L5StarR127J101T4Kind1Row259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row259_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row260_sub : n41SharedS10A6L5StarR127J101T4Kind1Row260 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row260_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row261_sub : n41SharedS10A6L5StarR127J101T4Kind1Row261 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row261_sub
theorem n41SharedS10A6L5StarR127J101T4Kind1Row262_sub : n41SharedS10A6L5StarR127J101T4Kind1Row262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind1Chunk13_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind1Row262_sub
end ProofLab.Erdos1011N41
