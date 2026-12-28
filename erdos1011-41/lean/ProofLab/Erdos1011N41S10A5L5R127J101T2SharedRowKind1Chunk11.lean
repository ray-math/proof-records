import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T2Kind1Row200 : Erdos1011Row := ⟨[(1837, (1 : Int)), (813, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row201 : Erdos1011Row := ⟨[(1838, (1 : Int)), (814, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row202 : Erdos1011Row := ⟨[(1844, (1 : Int)), (820, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row203 : Erdos1011Row := ⟨[(1846, (1 : Int)), (822, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row204 : Erdos1011Row := ⟨[(1848, (1 : Int)), (824, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row205 : Erdos1011Row := ⟨[(1860, (1 : Int)), (836, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row206 : Erdos1011Row := ⟨[(1861, (1 : Int)), (837, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row207 : Erdos1011Row := ⟨[(1862, (1 : Int)), (838, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row208 : Erdos1011Row := ⟨[(1864, (1 : Int)), (840, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row209 : Erdos1011Row := ⟨[(1868, (1 : Int)), (844, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row210 : Erdos1011Row := ⟨[(1876, (1 : Int)), (852, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A5L5R127J101T2Kind1Row214 : Erdos1011Row := ⟨[(1896, (1 : Int)), (872, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T2Kind1Chunk11 : List Erdos1011Row := [n41SharedS10A5L5R127J101T2Kind1Row200,n41SharedS10A5L5R127J101T2Kind1Row201,n41SharedS10A5L5R127J101T2Kind1Row202,n41SharedS10A5L5R127J101T2Kind1Row203,n41SharedS10A5L5R127J101T2Kind1Row204,n41SharedS10A5L5R127J101T2Kind1Row205,n41SharedS10A5L5R127J101T2Kind1Row206,n41SharedS10A5L5R127J101T2Kind1Row207,n41SharedS10A5L5R127J101T2Kind1Row208,n41SharedS10A5L5R127J101T2Kind1Row209,n41SharedS10A5L5R127J101T2Kind1Row210,n41SharedS10A5L5R127J101T2Kind1Row214]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T2Kind1Chunk11_eq : n41SharedS10A5L5R127J101T2Kind1Chunk11 = erdos1011LPSelectRows (coverPreRows 10 5 127 2 (erdos1011CapUniverse 10 5 5) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 5 127)) [200, 201, 202, 203, 204, 205, 206, 207, 208, 209, 210, 214] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T2Kind1Chunk11_sub : ∀ r ∈ n41SharedS10A5L5R127J101T2Kind1Chunk11, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T2Kind1Chunk11_eq] at hr
  apply cover_into_rows (k := 0)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T2Kind1Row200_sub : n41SharedS10A5L5R127J101T2Kind1Row200 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T2Kind1Row200_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row201_sub : n41SharedS10A5L5R127J101T2Kind1Row201 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T2Kind1Row201_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row202_sub : n41SharedS10A5L5R127J101T2Kind1Row202 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row202_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row203_sub : n41SharedS10A5L5R127J101T2Kind1Row203 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row203_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row204_sub : n41SharedS10A5L5R127J101T2Kind1Row204 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row204_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row205_sub : n41SharedS10A5L5R127J101T2Kind1Row205 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row205_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row206_sub : n41SharedS10A5L5R127J101T2Kind1Row206 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row206_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row207_sub : n41SharedS10A5L5R127J101T2Kind1Row207 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row207_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row208_sub : n41SharedS10A5L5R127J101T2Kind1Row208 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row208_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row209_sub : n41SharedS10A5L5R127J101T2Kind1Row209 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row209_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row210_sub : n41SharedS10A5L5R127J101T2Kind1Row210 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row210_sub
theorem n41SharedS10A5L5R127J101T2Kind1Row214_sub : n41SharedS10A5L5R127J101T2Kind1Row214 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 2 := by
  apply n41SharedS10A5L5R127J101T2Kind1Chunk11_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T2Kind1Row214_sub
end ProofLab.Erdos1011N41
