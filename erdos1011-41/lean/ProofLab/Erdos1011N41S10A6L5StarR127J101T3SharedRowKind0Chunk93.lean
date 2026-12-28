import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T3Kind0Row2100 : Erdos1011Row := ⟨[(35, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2101 : Erdos1011Row := ⟨[(36, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2105 : Erdos1011Row := ⟨[(58, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2106 : Erdos1011Row := ⟨[(59, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2108 : Erdos1011Row := ⟨[(69, (1 : Int)), (974, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2111 : Erdos1011Row := ⟨[(45, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2112 : Erdos1011Row := ⟨[(46, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2114 : Erdos1011Row := ⟨[(49, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2116 : Erdos1011Row := ⟨[(58, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2117 : Erdos1011Row := ⟨[(59, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2118 : Erdos1011Row := ⟨[(68, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T3Kind0Row2119 : Erdos1011Row := ⟨[(69, (1 : Int)), (980, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T3Kind0Chunk93 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T3Kind0Row2100,n41SharedS10A6L5StarR127J101T3Kind0Row2101,n41SharedS10A6L5StarR127J101T3Kind0Row2105,n41SharedS10A6L5StarR127J101T3Kind0Row2106,n41SharedS10A6L5StarR127J101T3Kind0Row2108,n41SharedS10A6L5StarR127J101T3Kind0Row2111,n41SharedS10A6L5StarR127J101T3Kind0Row2112,n41SharedS10A6L5StarR127J101T3Kind0Row2114,n41SharedS10A6L5StarR127J101T3Kind0Row2116,n41SharedS10A6L5StarR127J101T3Kind0Row2117,n41SharedS10A6L5StarR127J101T3Kind0Row2118,n41SharedS10A6L5StarR127J101T3Kind0Row2119]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk93_eq : n41SharedS10A6L5StarR127J101T3Kind0Chunk93 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 3) [2100, 2101, 2105, 2106, 2108, 2111, 2112, 2114, 2116, 2117, 2118, 2119] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T3Kind0Chunk93, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T3Kind0Chunk93_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2100_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2100 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2100_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2101_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2101 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2101_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2105_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2105 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2105_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2106_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2106 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2106_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2108_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2108 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2108_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2111_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2111 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2111_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2112_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2112 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2112_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2114_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2114 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2114_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2116_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2116 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2116_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2117_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2117 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2117_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2118_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2118 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2118_sub
theorem n41SharedS10A6L5StarR127J101T3Kind0Row2119_sub : n41SharedS10A6L5StarR127J101T3Kind0Row2119 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 3 := by
  apply n41SharedS10A6L5StarR127J101T3Kind0Chunk93_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T3Kind0Row2119_sub
end ProofLab.Erdos1011N41
