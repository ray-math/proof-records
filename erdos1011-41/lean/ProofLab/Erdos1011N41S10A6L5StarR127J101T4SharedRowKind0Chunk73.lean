import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2297 : Erdos1011Row := ⟨[(57, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2298 : Erdos1011Row := ⟨[(58, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2299 : Erdos1011Row := ⟨[(59, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2301 : Erdos1011Row := ⟨[(79, (1 : Int)), (1033, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2304 : Erdos1011Row := ⟨[(35, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2310 : Erdos1011Row := ⟨[(59, (1 : Int)), (1036, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2315 : Erdos1011Row := ⟨[(3, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2317 : Erdos1011Row := ⟨[(7, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2319 : Erdos1011Row := ⟨[(9, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2320 : Erdos1011Row := ⟨[(35, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2326 : Erdos1011Row := ⟨[(59, (1 : Int)), (1037, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2332 : Erdos1011Row := ⟨[(15, (1 : Int)), (1038, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk73 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2297,n41SharedS10A6L5StarR127J101T4Kind0Row2298,n41SharedS10A6L5StarR127J101T4Kind0Row2299,n41SharedS10A6L5StarR127J101T4Kind0Row2301,n41SharedS10A6L5StarR127J101T4Kind0Row2304,n41SharedS10A6L5StarR127J101T4Kind0Row2310,n41SharedS10A6L5StarR127J101T4Kind0Row2315,n41SharedS10A6L5StarR127J101T4Kind0Row2317,n41SharedS10A6L5StarR127J101T4Kind0Row2319,n41SharedS10A6L5StarR127J101T4Kind0Row2320,n41SharedS10A6L5StarR127J101T4Kind0Row2326,n41SharedS10A6L5StarR127J101T4Kind0Row2332]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk73_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk73 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2297, 2298, 2299, 2301, 2304, 2310, 2315, 2317, 2319, 2320, 2326, 2332] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk73, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk73_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2297_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2297 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2297_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2298_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2298 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2298_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2299_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2299 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2299_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2301_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2301 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2301_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2304_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2304 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2304_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2310_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2310 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2310_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2315_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2315 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2315_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2317_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2317 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2317_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2319_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2319 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2319_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2320_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2320 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2320_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2326_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2326 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2326_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2332_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2332 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk73_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2332_sub
end ProofLab.Erdos1011N41
