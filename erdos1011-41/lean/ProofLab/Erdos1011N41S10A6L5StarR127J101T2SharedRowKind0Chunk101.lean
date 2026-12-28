import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row2151 : Erdos1011Row := ⟨[(69, (1 : Int)), (984, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2153 : Erdos1011Row := ⟨[(996, (1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2154 : Erdos1011Row := ⟨[(78, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2155 : Erdos1011Row := ⟨[(79, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2156 : Erdos1011Row := ⟨[(89, (1 : Int)), (996, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2158 : Erdos1011Row := ⟨[(7, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2159 : Erdos1011Row := ⟨[(8, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2160 : Erdos1011Row := ⟨[(9, (1 : Int)), (997, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2164 : Erdos1011Row := ⟨[(998, (1 : Int)), (17, (-1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (78, (-1 : Int)), (79, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2165 : Erdos1011Row := ⟨[(17, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2166 : Erdos1011Row := ⟨[(18, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row2167 : Erdos1011Row := ⟨[(19, (1 : Int)), (998, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk101 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row2151,n41SharedS10A6L5StarR127J101T2Kind0Row2153,n41SharedS10A6L5StarR127J101T2Kind0Row2154,n41SharedS10A6L5StarR127J101T2Kind0Row2155,n41SharedS10A6L5StarR127J101T2Kind0Row2156,n41SharedS10A6L5StarR127J101T2Kind0Row2158,n41SharedS10A6L5StarR127J101T2Kind0Row2159,n41SharedS10A6L5StarR127J101T2Kind0Row2160,n41SharedS10A6L5StarR127J101T2Kind0Row2164,n41SharedS10A6L5StarR127J101T2Kind0Row2165,n41SharedS10A6L5StarR127J101T2Kind0Row2166,n41SharedS10A6L5StarR127J101T2Kind0Row2167]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk101_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk101 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [2151, 2153, 2154, 2155, 2156, 2158, 2159, 2160, 2164, 2165, 2166, 2167] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk101, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk101_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2151_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2151 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2151_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2153_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2153 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2153_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2154_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2154 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2154_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2155_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2155 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2155_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2156_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2156 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2156_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2158_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2158 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2158_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2159_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2159 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2159_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2160_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2160 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2160_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2164_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2164 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2164_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2165_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2165 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2165_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2166_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2166 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2166_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row2167_sub : n41SharedS10A6L5StarR127J101T2Kind0Row2167 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk101_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row2167_sub
end ProofLab.Erdos1011N41
