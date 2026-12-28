import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A7L5EdgeR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row290 : Erdos1011Row := ⟨[(17, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row291 : Erdos1011Row := ⟨[(47, (1 : Int)), (246, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row295 : Erdos1011Row := ⟨[(47, (1 : Int)), (248, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row303 : Erdos1011Row := ⟨[(15, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row304 : Erdos1011Row := ⟨[(17, (1 : Int)), (262, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row318 : Erdos1011Row := ⟨[(35, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row319 : Erdos1011Row := ⟨[(37, (1 : Int)), (268, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row322 : Erdos1011Row := ⟨[(3, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row325 : Erdos1011Row := ⟨[(35, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row326 : Erdos1011Row := ⟨[(37, (1 : Int)), (269, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row330 : Erdos1011Row := ⟨[(15, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row331 : Erdos1011Row := ⟨[(17, (1 : Int)), (270, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6 : List Erdos1011Row := [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row290,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row291,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row295,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row303,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row304,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row318,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row319,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row322,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row325,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row326,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row330,n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row331]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_eq : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6 = erdos1011LPSelectRows (preColourRows 10 5 7 71 15 1 255 229 2) [290, 291, 295, 303, 304, 318, 319, 322, 325, 326, 330, 331] := by
  decide +kernel
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub : ∀ r ∈ n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6, r ∈ n41ConditionalR255E10Rows := by
  intro r hr
  rw [n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_eq] at hr
  unfold n41ConditionalR255E10Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row290_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row290 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row290_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row291_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row291 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row291_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row295_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row295 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row295_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row303_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row303 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row303_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row304_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row304 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row304_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row318_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row318 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row318_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row319_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row319 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row319_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row322_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row322 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row322_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row325_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row325 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row325_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row326_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row326 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row326_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row330_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row330 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row330_sub
theorem n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row331_sub : n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row331 ∈ n41ConditionalR255E10Rows := by
  apply n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Chunk6_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A7L5EdgeR255J229T2Kind0Row331_sub
end ProofLab.Erdos1011N41
