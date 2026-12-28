import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R253J101T4Kind0Row936 : Erdos1011Row := ⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row942 : Erdos1011Row := ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row945 : Erdos1011Row := ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row947 : Erdos1011Row := ⟨[(67, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row948 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row954 : Erdos1011Row := ⟨[(67, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row958 : Erdos1011Row := ⟨[(3, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row960 : Erdos1011Row := ⟨[(7, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row961 : Erdos1011Row := ⟨[(8, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row965 : Erdos1011Row := ⟨[(67, (1 : Int)), (557, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row970 : Erdos1011Row := ⟨[(16, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R253J101T4Kind0Row976 : Erdos1011Row := ⟨[(67, (1 : Int)), (558, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R253J101T4Kind0Chunk23 : List Erdos1011Row := [n41SharedS10A5L5R253J101T4Kind0Row936,n41SharedS10A5L5R253J101T4Kind0Row942,n41SharedS10A5L5R253J101T4Kind0Row945,n41SharedS10A5L5R253J101T4Kind0Row947,n41SharedS10A5L5R253J101T4Kind0Row948,n41SharedS10A5L5R253J101T4Kind0Row954,n41SharedS10A5L5R253J101T4Kind0Row958,n41SharedS10A5L5R253J101T4Kind0Row960,n41SharedS10A5L5R253J101T4Kind0Row961,n41SharedS10A5L5R253J101T4Kind0Row965,n41SharedS10A5L5R253J101T4Kind0Row970,n41SharedS10A5L5R253J101T4Kind0Row976]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R253J101T4Kind0Chunk23_eq : n41SharedS10A5L5R253J101T4Kind0Chunk23 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 253 101 4) [936, 942, 945, 947, 948, 954, 958, 960, 961, 965, 970, 976] := by
  decide +kernel
theorem n41SharedS10A5L5R253J101T4Kind0Chunk23_sub : ∀ r ∈ n41SharedS10A5L5R253J101T4Kind0Chunk23, r ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  intro r hr
  rw [n41SharedS10A5L5R253J101T4Kind0Chunk23_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R253J101T4Kind0Row936_sub : n41SharedS10A5L5R253J101T4Kind0Row936 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R253J101T4Kind0Row936_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row942_sub : n41SharedS10A5L5R253J101T4Kind0Row942 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R253J101T4Kind0Row942_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row945_sub : n41SharedS10A5L5R253J101T4Kind0Row945 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row945_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row947_sub : n41SharedS10A5L5R253J101T4Kind0Row947 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row947_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row948_sub : n41SharedS10A5L5R253J101T4Kind0Row948 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row948_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row954_sub : n41SharedS10A5L5R253J101T4Kind0Row954 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row954_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row958_sub : n41SharedS10A5L5R253J101T4Kind0Row958 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row958_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row960_sub : n41SharedS10A5L5R253J101T4Kind0Row960 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row960_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row961_sub : n41SharedS10A5L5R253J101T4Kind0Row961 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row961_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row965_sub : n41SharedS10A5L5R253J101T4Kind0Row965 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row965_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row970_sub : n41SharedS10A5L5R253J101T4Kind0Row970 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row970_sub
theorem n41SharedS10A5L5R253J101T4Kind0Row976_sub : n41SharedS10A5L5R253J101T4Kind0Row976 ∈ erdos1011LPRows 10 5 5 71 21 0 253 101 4 := by
  apply n41SharedS10A5L5R253J101T4Kind0Chunk23_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R253J101T4Kind0Row976_sub
end ProofLab.Erdos1011N41
