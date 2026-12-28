import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2224 : Erdos1011Row := ⟨[(89, (1 : Int)), (1012, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2226 : Erdos1011Row := ⟨[(14, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2227 : Erdos1011Row := ⟨[(17, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2228 : Erdos1011Row := ⟨[(18, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2229 : Erdos1011Row := ⟨[(19, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2230 : Erdos1011Row := ⟨[(47, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2231 : Erdos1011Row := ⟨[(48, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2232 : Erdos1011Row := ⟨[(49, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2233 : Erdos1011Row := ⟨[(78, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2234 : Erdos1011Row := ⟨[(79, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2235 : Erdos1011Row := ⟨[(89, (1 : Int)), (1014, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2238 : Erdos1011Row := ⟨[(27, (1 : Int)), (1016, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk100 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2224,n41SharedS10A6L5StarR127J101T3Kind0Row2226,n41SharedS10A6L5StarR127J101T3Kind0Row2227,n41SharedS10A6L5StarR127J101T3Kind0Row2228,n41SharedS10A6L5StarR127J101T3Kind0Row2229,n41SharedS10A6L5StarR127J101T3Kind0Row2230,n41SharedS10A6L5StarR127J101T3Kind0Row2231,n41SharedS10A6L5StarR127J101T3Kind0Row2232,n41SharedS10A6L5StarR127J101T3Kind0Row2233,n41SharedS10A6L5StarR127J101T3Kind0Row2234,n41SharedS10A6L5StarR127J101T3Kind0Row2235,n41SharedS10A6L5StarR127J101T3Kind0Row2238]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk100_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk100 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2224, 2226, 2227, 2228, 2229, 2230, 2231, 2232, 2233, 2234, 2235, 2238] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk100, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk100_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2224_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2224 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2224_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2226_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2226 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2226_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2227_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2227 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2227_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2228_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2228 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2228_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2229_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2229 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2229_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2230_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2230 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2230_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2231_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2231 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2231_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2232_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2232 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2232_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2233_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2233 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2233_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2234_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2234 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2234_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2235_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2235 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2235_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2238_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2238 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk100_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2238_sub
end ProofLab.Erdos1011N41
