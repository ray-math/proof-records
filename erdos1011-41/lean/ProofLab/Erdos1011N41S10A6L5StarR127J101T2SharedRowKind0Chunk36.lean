import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row933 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row935 : Erdos1011Row := ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row936 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row937 : Erdos1011Row := ⟨[(67, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row938 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row941 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row942 : Erdos1011Row := ⟨[(37, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row944 : Erdos1011Row := ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row945 : Erdos1011Row := ⟨[(68, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row948 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row950 : Erdos1011Row := ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row951 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk36 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row933,n41SharedS10A6L5StarR127J101T2Kind0Row935,n41SharedS10A6L5StarR127J101T2Kind0Row936,n41SharedS10A6L5StarR127J101T2Kind0Row937,n41SharedS10A6L5StarR127J101T2Kind0Row938,n41SharedS10A6L5StarR127J101T2Kind0Row941,n41SharedS10A6L5StarR127J101T2Kind0Row942,n41SharedS10A6L5StarR127J101T2Kind0Row944,n41SharedS10A6L5StarR127J101T2Kind0Row945,n41SharedS10A6L5StarR127J101T2Kind0Row948,n41SharedS10A6L5StarR127J101T2Kind0Row950,n41SharedS10A6L5StarR127J101T2Kind0Row951]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk36_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk36 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [933, 935, 936, 937, 938, 941, 942, 944, 945, 948, 950, 951] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk36, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk36_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row933_sub : n41SharedS10A6L5StarR127J101T2Kind0Row933 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row933_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row935_sub : n41SharedS10A6L5StarR127J101T2Kind0Row935 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row935_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row936_sub : n41SharedS10A6L5StarR127J101T2Kind0Row936 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row936_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row937_sub : n41SharedS10A6L5StarR127J101T2Kind0Row937 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row937_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row938_sub : n41SharedS10A6L5StarR127J101T2Kind0Row938 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row938_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row941_sub : n41SharedS10A6L5StarR127J101T2Kind0Row941 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row941_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row942_sub : n41SharedS10A6L5StarR127J101T2Kind0Row942 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row942_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row944_sub : n41SharedS10A6L5StarR127J101T2Kind0Row944 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row944_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row945_sub : n41SharedS10A6L5StarR127J101T2Kind0Row945 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row945_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row948_sub : n41SharedS10A6L5StarR127J101T2Kind0Row948 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row948_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row950_sub : n41SharedS10A6L5StarR127J101T2Kind0Row950 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row950_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row951_sub : n41SharedS10A6L5StarR127J101T2Kind0Row951 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk36_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row951_sub
end ProofLab.Erdos1011N41
