import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A5L5R255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1680 : Erdos1011Row := ⟨[(9, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1682 : Erdos1011Row := ⟨[(59, (1 : Int)), (901, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1685 : Erdos1011Row := ⟨[(15, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1688 : Erdos1011Row := ⟨[(58, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1689 : Erdos1011Row := ⟨[(59, (1 : Int)), (902, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1693 : Erdos1011Row := ⟨[(28, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1694 : Erdos1011Row := ⟨[(29, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1696 : Erdos1011Row := ⟨[(59, (1 : Int)), (904, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1701 : Erdos1011Row := ⟨[(8, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1702 : Erdos1011Row := ⟨[(9, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1704 : Erdos1011Row := ⟨[(28, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A5L5R255J229T2Kind0Row1705 : Erdos1011Row := ⟨[(29, (1 : Int)), (905, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58 : List Erdos1011Row := [n41SharedConditionalS10A5L5R255J229T2Kind0Row1680,n41SharedConditionalS10A5L5R255J229T2Kind0Row1682,n41SharedConditionalS10A5L5R255J229T2Kind0Row1685,n41SharedConditionalS10A5L5R255J229T2Kind0Row1688,n41SharedConditionalS10A5L5R255J229T2Kind0Row1689,n41SharedConditionalS10A5L5R255J229T2Kind0Row1693,n41SharedConditionalS10A5L5R255J229T2Kind0Row1694,n41SharedConditionalS10A5L5R255J229T2Kind0Row1696,n41SharedConditionalS10A5L5R255J229T2Kind0Row1701,n41SharedConditionalS10A5L5R255J229T2Kind0Row1702,n41SharedConditionalS10A5L5R255J229T2Kind0Row1704,n41SharedConditionalS10A5L5R255J229T2Kind0Row1705]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_eq : n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58 = erdos1011LPSelectRows (preColourRows 10 5 5 71 21 0 255 229 2) [1680, 1682, 1685, 1688, 1689, 1693, 1694, 1696, 1701, 1702, 1704, 1705] := by
  decide +kernel
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub : ∀ r ∈ n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58, r ∈ n41ConditionalR255Rows := by
  intro r hr
  rw [n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_eq] at hr
  unfold n41ConditionalR255Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1680_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1680 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1680_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1682_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1682 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1682_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1685_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1685 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1685_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1688_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1688 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1688_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1689_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1689 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1689_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1693_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1693 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1693_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1694_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1694 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1694_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1696_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1696 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1696_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1701_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1701 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1701_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1702_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1702 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1702_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1704_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1704 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1704_sub
theorem n41SharedConditionalS10A5L5R255J229T2Kind0Row1705_sub : n41SharedConditionalS10A5L5R255J229T2Kind0Row1705 ∈ n41ConditionalR255Rows := by
  apply n41SharedConditionalS10A5L5R255J229T2Kind0Chunk58_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A5L5R255J229T2Kind0Row1705_sub
end ProofLab.Erdos1011N41
