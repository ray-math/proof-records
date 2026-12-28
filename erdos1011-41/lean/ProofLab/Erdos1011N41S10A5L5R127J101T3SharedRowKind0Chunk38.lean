import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A5L5R127J101T3Kind0Row930 : Erdos1011Row := ⟨[(68, (1 : Int)), (550, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row934 : Erdos1011Row := ⟨[(27, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row935 : Erdos1011Row := ⟨[(28, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row936 : Erdos1011Row := ⟨[(67, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row937 : Erdos1011Row := ⟨[(68, (1 : Int)), (552, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row942 : Erdos1011Row := ⟨[(7, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row943 : Erdos1011Row := ⟨[(8, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row945 : Erdos1011Row := ⟨[(27, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row946 : Erdos1011Row := ⟨[(28, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row947 : Erdos1011Row := ⟨[(67, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row948 : Erdos1011Row := ⟨[(68, (1 : Int)), (553, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A5L5R127J101T3Kind0Row951 : Erdos1011Row := ⟨[(36, (1 : Int)), (556, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A5L5R127J101T3Kind0Chunk38 : List Erdos1011Row := [n41SharedS10A5L5R127J101T3Kind0Row930,n41SharedS10A5L5R127J101T3Kind0Row934,n41SharedS10A5L5R127J101T3Kind0Row935,n41SharedS10A5L5R127J101T3Kind0Row936,n41SharedS10A5L5R127J101T3Kind0Row937,n41SharedS10A5L5R127J101T3Kind0Row942,n41SharedS10A5L5R127J101T3Kind0Row943,n41SharedS10A5L5R127J101T3Kind0Row945,n41SharedS10A5L5R127J101T3Kind0Row946,n41SharedS10A5L5R127J101T3Kind0Row947,n41SharedS10A5L5R127J101T3Kind0Row948,n41SharedS10A5L5R127J101T3Kind0Row951]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A5L5R127J101T3Kind0Chunk38_eq : n41SharedS10A5L5R127J101T3Kind0Chunk38 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 127 101 3) [930, 934, 935, 936, 937, 942, 943, 945, 946, 947, 948, 951] := by
  decide +kernel
theorem n41SharedS10A5L5R127J101T3Kind0Chunk38_sub : ∀ r ∈ n41SharedS10A5L5R127J101T3Kind0Chunk38, r ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  intro r hr
  rw [n41SharedS10A5L5R127J101T3Kind0Chunk38_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A5L5R127J101T3Kind0Row930_sub : n41SharedS10A5L5R127J101T3Kind0Row930 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A5L5R127J101T3Kind0Row930_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row934_sub : n41SharedS10A5L5R127J101T3Kind0Row934 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A5L5R127J101T3Kind0Row934_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row935_sub : n41SharedS10A5L5R127J101T3Kind0Row935 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row935_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row936_sub : n41SharedS10A5L5R127J101T3Kind0Row936 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row936_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row937_sub : n41SharedS10A5L5R127J101T3Kind0Row937 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row937_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row942_sub : n41SharedS10A5L5R127J101T3Kind0Row942 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row942_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row943_sub : n41SharedS10A5L5R127J101T3Kind0Row943 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row943_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row945_sub : n41SharedS10A5L5R127J101T3Kind0Row945 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row945_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row946_sub : n41SharedS10A5L5R127J101T3Kind0Row946 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row946_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row947_sub : n41SharedS10A5L5R127J101T3Kind0Row947 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row947_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row948_sub : n41SharedS10A5L5R127J101T3Kind0Row948 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row948_sub
theorem n41SharedS10A5L5R127J101T3Kind0Row951_sub : n41SharedS10A5L5R127J101T3Kind0Row951 ∈ erdos1011LPRows 10 5 5 71 21 0 127 101 3 := by
  apply n41SharedS10A5L5R127J101T3Kind0Chunk38_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A5L5R127J101T3Kind0Row951_sub
end ProofLab.Erdos1011N41
