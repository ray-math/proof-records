import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row1775 : Erdos1011Row := ⟨[(89, (1 : Int)), (870, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1776 : Erdos1011Row := ⟨[(872, (1 : Int)), (28, (-1 : Int)), (29, (-1 : Int)), (89, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1777 : Erdos1011Row := ⟨[(28, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1778 : Erdos1011Row := ⟨[(29, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1779 : Erdos1011Row := ⟨[(89, (1 : Int)), (872, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1782 : Erdos1011Row := ⟨[(8, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1783 : Erdos1011Row := ⟨[(9, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1785 : Erdos1011Row := ⟨[(29, (1 : Int)), (873, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1788 : Erdos1011Row := ⟨[(38, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1789 : Erdos1011Row := ⟨[(39, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1790 : Erdos1011Row := ⟨[(89, (1 : Int)), (876, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row1792 : Erdos1011Row := ⟨[(3, (1 : Int)), (877, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk52 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row1775,n41SharedS10A6L5StarR255J229T4Kind0Row1776,n41SharedS10A6L5StarR255J229T4Kind0Row1777,n41SharedS10A6L5StarR255J229T4Kind0Row1778,n41SharedS10A6L5StarR255J229T4Kind0Row1779,n41SharedS10A6L5StarR255J229T4Kind0Row1782,n41SharedS10A6L5StarR255J229T4Kind0Row1783,n41SharedS10A6L5StarR255J229T4Kind0Row1785,n41SharedS10A6L5StarR255J229T4Kind0Row1788,n41SharedS10A6L5StarR255J229T4Kind0Row1789,n41SharedS10A6L5StarR255J229T4Kind0Row1790,n41SharedS10A6L5StarR255J229T4Kind0Row1792]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk52_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk52 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [1775, 1776, 1777, 1778, 1779, 1782, 1783, 1785, 1788, 1789, 1790, 1792] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk52, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk52_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1775_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1775 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1775_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1776_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1776 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1776_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1777_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1777 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1777_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1778_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1778 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1778_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1779_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1779 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1779_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1782_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1782 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1782_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1783_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1783 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1783_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1785_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1785 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1785_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1788_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1788 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1788_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1789_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1789 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1789_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1790_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1790 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1790_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row1792_sub : n41SharedS10A6L5StarR255J229T4Kind0Row1792 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk52_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row1792_sub
end ProofLab.Erdos1011N41
