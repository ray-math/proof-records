import ProofLab.Erdos1011N41HybridSubsetHelper
import ProofLab.Erdos1011N41ConditionalS10A6L5StarR255J229T2Rows
namespace ProofLab.Erdos1011N41
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1759 : Erdos1011Row := ⟨[(49, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1762 : Erdos1011Row := ⟨[(59, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1764 : Erdos1011Row := ⟨[(69, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1765 : Erdos1011Row := ⟨[(79, (1 : Int)), (856, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1766 : Erdos1011Row := ⟨[(868, (1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1767 : Erdos1011Row := ⟨[(89, (1 : Int)), (868, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1768 : Erdos1011Row := ⟨[(869, (1 : Int)), (8, (-1 : Int)), (9, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1769 : Erdos1011Row := ⟨[(8, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1770 : Erdos1011Row := ⟨[(9, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1771 : Erdos1011Row := ⟨[(89, (1 : Int)), (869, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1772 : Erdos1011Row := ⟨[(870, (1 : Int)), (18, (-1 : Int)), (19, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1773 : Erdos1011Row := ⟨[(18, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66 : List Erdos1011Row := [n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1759,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1762,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1764,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1765,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1766,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1767,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1768,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1769,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1770,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1771,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1772,n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1773]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_eq : n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 2) [1759, 1762, 1764, 1765, 1766, 1767, 1768, 1769, 1770, 1771, 1772, 1773] := by
  decide +kernel
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub : ∀ r ∈ n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66, r ∈ n41ConditionalR255E15Rows := by
  intro r hr
  rw [n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_eq] at hr
  unfold n41ConditionalR255E15Rows
  apply List.mem_append_left
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1759_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1759 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact List.mem_cons_self
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1759_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1762_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1762 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1762_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1764_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1764 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1764_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1765_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1765 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1765_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1766_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1766 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1766_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1767_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1767 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1767_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1768_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1768 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1768_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1769_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1769 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1769_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1770_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1770 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1770_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1771_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1771 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1771_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1772_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1772 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1772_sub
theorem n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1773_sub : n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1773 ∈ n41ConditionalR255E15Rows := by
  apply n41SharedConditionalS10A6L5StarR255J229T2Kind0Chunk66_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedConditionalS10A6L5StarR255J229T2Kind0Row1773_sub
end ProofLab.Erdos1011N41
