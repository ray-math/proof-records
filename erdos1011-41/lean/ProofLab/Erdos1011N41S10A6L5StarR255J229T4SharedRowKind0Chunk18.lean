import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T4Kind0Row719 : Erdos1011Row := ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row723 : Erdos1011Row := ⟨[(68, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row725 : Erdos1011Row := ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row726 : Erdos1011Row := ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row729 : Erdos1011Row := ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row730 : Erdos1011Row := ⟨[(68, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row732 : Erdos1011Row := ⟨[(14, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row733 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row734 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row737 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row741 : Erdos1011Row := ⟨[(68, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR255J229T4Kind0Row746 : Erdos1011Row := ⟨[(28, (1 : Int)), (472, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T4Kind0Chunk18 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T4Kind0Row719,n41SharedS10A6L5StarR255J229T4Kind0Row723,n41SharedS10A6L5StarR255J229T4Kind0Row725,n41SharedS10A6L5StarR255J229T4Kind0Row726,n41SharedS10A6L5StarR255J229T4Kind0Row729,n41SharedS10A6L5StarR255J229T4Kind0Row730,n41SharedS10A6L5StarR255J229T4Kind0Row732,n41SharedS10A6L5StarR255J229T4Kind0Row733,n41SharedS10A6L5StarR255J229T4Kind0Row734,n41SharedS10A6L5StarR255J229T4Kind0Row737,n41SharedS10A6L5StarR255J229T4Kind0Row741,n41SharedS10A6L5StarR255J229T4Kind0Row746]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk18_eq : n41SharedS10A6L5StarR255J229T4Kind0Chunk18 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 255 229 4) [719, 723, 725, 726, 729, 730, 732, 733, 734, 737, 741, 746] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T4Kind0Chunk18, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T4Kind0Chunk18_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T4Kind0Row719_sub : n41SharedS10A6L5StarR255J229T4Kind0Row719 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row719_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row723_sub : n41SharedS10A6L5StarR255J229T4Kind0Row723 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row723_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row725_sub : n41SharedS10A6L5StarR255J229T4Kind0Row725 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row725_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row726_sub : n41SharedS10A6L5StarR255J229T4Kind0Row726 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row726_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row729_sub : n41SharedS10A6L5StarR255J229T4Kind0Row729 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row729_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row730_sub : n41SharedS10A6L5StarR255J229T4Kind0Row730 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row730_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row732_sub : n41SharedS10A6L5StarR255J229T4Kind0Row732 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row732_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row733_sub : n41SharedS10A6L5StarR255J229T4Kind0Row733 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row733_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row734_sub : n41SharedS10A6L5StarR255J229T4Kind0Row734 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row734_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row737_sub : n41SharedS10A6L5StarR255J229T4Kind0Row737 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row737_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row741_sub : n41SharedS10A6L5StarR255J229T4Kind0Row741 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row741_sub
theorem n41SharedS10A6L5StarR255J229T4Kind0Row746_sub : n41SharedS10A6L5StarR255J229T4Kind0Row746 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 4 := by
  apply n41SharedS10A6L5StarR255J229T4Kind0Chunk18_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T4Kind0Row746_sub
end ProofLab.Erdos1011N41
