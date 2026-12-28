import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row2857 : Erdos1011Row := ⟨[(26, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2858 : Erdos1011Row := ⟨[(56, (1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row2859 : Erdos1011Row := ⟨[(4, (1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk84 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row2857,n41SharedS10A6L5StarR127J101T4Kind0Row2858,n41SharedS10A6L5StarR127J101T4Kind0Row2859]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk84_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk84 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [2857, 2858, 2859] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk84_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk84, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk84_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2857_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2857 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk84_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2857_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2858_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2858 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2858_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row2859_sub : n41SharedS10A6L5StarR127J101T4Kind0Row2859 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk84_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row2859_sub
end ProofLab.Erdos1011N41
