import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T4Kind0Row253 : Erdos1011Row := ⟨[(16, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row254 : Erdos1011Row := ⟨[(35, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row255 : Erdos1011Row := ⟨[(36, (1 : Int)), (206, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row259 : Erdos1011Row := ⟨[(46, (1 : Int)), (212, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row262 : Erdos1011Row := ⟨[(14, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row263 : Erdos1011Row := ⟨[(15, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row264 : Erdos1011Row := ⟨[(16, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row265 : Erdos1011Row := ⟨[(45, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row266 : Erdos1011Row := ⟨[(46, (1 : Int)), (214, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row273 : Erdos1011Row := ⟨[(46, (1 : Int)), (216, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row284 : Erdos1011Row := ⟨[(7, (1 : Int)), (233, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T4Kind0Row289 : Erdos1011Row := ⟨[(3, (1 : Int)), (237, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T4Kind0Chunk7 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T4Kind0Row253,n41SharedS10A6L5StarR127J101T4Kind0Row254,n41SharedS10A6L5StarR127J101T4Kind0Row255,n41SharedS10A6L5StarR127J101T4Kind0Row259,n41SharedS10A6L5StarR127J101T4Kind0Row262,n41SharedS10A6L5StarR127J101T4Kind0Row263,n41SharedS10A6L5StarR127J101T4Kind0Row264,n41SharedS10A6L5StarR127J101T4Kind0Row265,n41SharedS10A6L5StarR127J101T4Kind0Row266,n41SharedS10A6L5StarR127J101T4Kind0Row273,n41SharedS10A6L5StarR127J101T4Kind0Row284,n41SharedS10A6L5StarR127J101T4Kind0Row289]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk7_eq : n41SharedS10A6L5StarR127J101T4Kind0Chunk7 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 4) [253, 254, 255, 259, 262, 263, 264, 265, 266, 273, 284, 289] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T4Kind0Chunk7, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T4Kind0Chunk7_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T4Kind0Row253_sub : n41SharedS10A6L5StarR127J101T4Kind0Row253 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row253_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row254_sub : n41SharedS10A6L5StarR127J101T4Kind0Row254 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row254_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row255_sub : n41SharedS10A6L5StarR127J101T4Kind0Row255 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row255_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row259_sub : n41SharedS10A6L5StarR127J101T4Kind0Row259 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row259_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row262_sub : n41SharedS10A6L5StarR127J101T4Kind0Row262 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row262_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row263_sub : n41SharedS10A6L5StarR127J101T4Kind0Row263 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row263_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row264_sub : n41SharedS10A6L5StarR127J101T4Kind0Row264 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row264_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row265_sub : n41SharedS10A6L5StarR127J101T4Kind0Row265 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row265_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row266_sub : n41SharedS10A6L5StarR127J101T4Kind0Row266 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row266_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row273_sub : n41SharedS10A6L5StarR127J101T4Kind0Row273 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row273_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row284_sub : n41SharedS10A6L5StarR127J101T4Kind0Row284 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row284_sub
theorem n41SharedS10A6L5StarR127J101T4Kind0Row289_sub : n41SharedS10A6L5StarR127J101T4Kind0Row289 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 4 := by
  apply n41SharedS10A6L5StarR127J101T4Kind0Chunk7_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T4Kind0Row289_sub
end ProofLab.Erdos1011N41
