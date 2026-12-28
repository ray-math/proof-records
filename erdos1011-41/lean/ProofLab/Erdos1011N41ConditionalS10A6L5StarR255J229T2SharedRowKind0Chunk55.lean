import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1493 : Erdos1011Row := ⟨[(17, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1495 : Erdos1011Row := ⟨[(35, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1496 : Erdos1011Row := ⟨[(37, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1497 : Erdos1011Row := ⟨[(39, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1499 : Erdos1011Row := ⟨[(59, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1500 : Erdos1011Row := ⟨[(79, (1 : Int)), (782, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1503 : Erdos1011Row := ⟨[(47, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1504 : Erdos1011Row := ⟨[(49, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1506 : Erdos1011Row := ⟨[(59, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1507 : Erdos1011Row := ⟨[(79, (1 : Int)), (788, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1509 : Erdos1011Row := ⟨[(14, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1510 : Erdos1011Row := ⟨[(15, (1 : Int)), (790, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1493,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1495,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1496,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1497,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1499,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1500,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1503,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1504,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1506,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1507,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1509,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1510]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1493, 1495, 1496, 1497, 1499, 1500, 1503, 1504, 1506, 1507, 1509, 1510] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1493_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1493 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1493_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1495_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1495 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1495_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1496_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1496 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1496_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1497_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1497 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1497_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1499_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1499 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1499_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1500_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1500 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1500_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1503_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1503 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1503_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1504_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1504 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1504_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1506_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1506 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1506_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1507_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1507 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1507_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1509_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1509 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1509_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1510_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1510 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk55_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1510_sub
end ProofLab.Erdos1011N41
