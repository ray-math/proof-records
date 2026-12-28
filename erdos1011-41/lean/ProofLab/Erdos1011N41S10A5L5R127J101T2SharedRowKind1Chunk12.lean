import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row215 : Erdos1011Row := ⟨[(1897, (1 : Int)), (873, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row217 : Erdos1011Row := ⟨[(1901, (1 : Int)), (877, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row219 : Erdos1011Row := ⟨[(1908, (1 : Int)), (884, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row220 : Erdos1011Row := ⟨[(1910, (1 : Int)), (886, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row221 : Erdos1011Row := ⟨[(1912, (1 : Int)), (888, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row223 : Erdos1011Row := ⟨[(1925, (1 : Int)), (901, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row224 : Erdos1011Row := ⟨[(1926, (1 : Int)), (902, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row225 : Erdos1011Row := ⟨[(1928, (1 : Int)), (904, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row226 : Erdos1011Row := ⟨[(1929, (1 : Int)), (905, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row227 : Erdos1011Row := ⟨[(1932, (1 : Int)), (908, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row228 : Erdos1011Row := ⟨[(1933, (1 : Int)), (909, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row229 : Erdos1011Row := ⟨[(1934, (1 : Int)), (910, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk12 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row215,n41SharedS10A5L5R127J101T2Kind1Row217,n41SharedS10A5L5R127J101T2Kind1Row219,n41SharedS10A5L5R127J101T2Kind1Row220,n41SharedS10A5L5R127J101T2Kind1Row221,n41SharedS10A5L5R127J101T2Kind1Row223,n41SharedS10A5L5R127J101T2Kind1Row224,n41SharedS10A5L5R127J101T2Kind1Row225,n41SharedS10A5L5R127J101T2Kind1Row226,n41SharedS10A5L5R127J101T2Kind1Row227,n41SharedS10A5L5R127J101T2Kind1Row228,n41SharedS10A5L5R127J101T2Kind1Row229]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk12_eq : n41SharedS10A5L5R127J101T2Kind1Chunk12 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [215, 217, 219, 220, 221, 223, 224, 225, 226, 227, 228, 229] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk12_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk12, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk12_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row215_sub : n41SharedS10A5L5R127J101T2Kind1Row215 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row215_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row217_sub : n41SharedS10A5L5R127J101T2Kind1Row217 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row217_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row219_sub : n41SharedS10A5L5R127J101T2Kind1Row219 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row219_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row220_sub : n41SharedS10A5L5R127J101T2Kind1Row220 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row220_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row221_sub : n41SharedS10A5L5R127J101T2Kind1Row221 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row221_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row223_sub : n41SharedS10A5L5R127J101T2Kind1Row223 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row223_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row224_sub : n41SharedS10A5L5R127J101T2Kind1Row224 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row224_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row225_sub : n41SharedS10A5L5R127J101T2Kind1Row225 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row225_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row226_sub : n41SharedS10A5L5R127J101T2Kind1Row226 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row226_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row227_sub : n41SharedS10A5L5R127J101T2Kind1Row227 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row227_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row228_sub : n41SharedS10A5L5R127J101T2Kind1Row228 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row228_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row229_sub : n41SharedS10A5L5R127J101T2Kind1Row229 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk12_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row229_sub
end ProofLab.Erdos1011N41
