import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR127J101T2Kind0Row718 : Erdos1011Row := ⟨[(35, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row719 : Erdos1011Row := ⟨[(36, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row722 : Erdos1011Row := ⟨[(58, (1 : Int)), (462, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row725 : Erdos1011Row := ⟨[(45, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row726 : Erdos1011Row := ⟨[(46, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row727 : Erdos1011Row := ⟨[(48, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row729 : Erdos1011Row := ⟨[(58, (1 : Int)), (468, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row732 : Erdos1011Row := ⟨[(14, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row733 : Erdos1011Row := ⟨[(15, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row734 : Erdos1011Row := ⟨[(16, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row736 : Erdos1011Row := ⟨[(45, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
def n41SharedS10A6L5StarR127J101T2Kind0Row737 : Erdos1011Row := ⟨[(46, (1 : Int)), (470, (-1 : Int))], none, some (0 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR127J101T2Kind0Chunk27 : List Erdos1011Row := [n41SharedS10A6L5StarR127J101T2Kind0Row718,n41SharedS10A6L5StarR127J101T2Kind0Row719,n41SharedS10A6L5StarR127J101T2Kind0Row722,n41SharedS10A6L5StarR127J101T2Kind0Row725,n41SharedS10A6L5StarR127J101T2Kind0Row726,n41SharedS10A6L5StarR127J101T2Kind0Row727,n41SharedS10A6L5StarR127J101T2Kind0Row729,n41SharedS10A6L5StarR127J101T2Kind0Row732,n41SharedS10A6L5StarR127J101T2Kind0Row733,n41SharedS10A6L5StarR127J101T2Kind0Row734,n41SharedS10A6L5StarR127J101T2Kind0Row736,n41SharedS10A6L5StarR127J101T2Kind0Row737]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk27_eq : n41SharedS10A6L5StarR127J101T2Kind0Chunk27 = erdos1011LPSelectRows (preColourRows 10 5 6 71 19 2 127 101 2) [718, 719, 722, 725, 726, 727, 729, 732, 733, 734, 736, 737] := by
  decide +kernel
theorem n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub : ∀ r ∈ n41SharedS10A6L5StarR127J101T2Kind0Chunk27, r ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  intro r hr
  rw [n41SharedS10A6L5StarR127J101T2Kind0Chunk27_eq] at hr
  apply pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR127J101T2Kind0Row718_sub : n41SharedS10A6L5StarR127J101T2Kind0Row718 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row718_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row719_sub : n41SharedS10A6L5StarR127J101T2Kind0Row719 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row719_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row722_sub : n41SharedS10A6L5StarR127J101T2Kind0Row722 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row722_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row725_sub : n41SharedS10A6L5StarR127J101T2Kind0Row725 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row725_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row726_sub : n41SharedS10A6L5StarR127J101T2Kind0Row726 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row726_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row727_sub : n41SharedS10A6L5StarR127J101T2Kind0Row727 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row727_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row729_sub : n41SharedS10A6L5StarR127J101T2Kind0Row729 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row729_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row732_sub : n41SharedS10A6L5StarR127J101T2Kind0Row732 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row732_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row733_sub : n41SharedS10A6L5StarR127J101T2Kind0Row733 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row733_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row734_sub : n41SharedS10A6L5StarR127J101T2Kind0Row734 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row734_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row736_sub : n41SharedS10A6L5StarR127J101T2Kind0Row736 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row736_sub
theorem n41SharedS10A6L5StarR127J101T2Kind0Row737_sub : n41SharedS10A6L5StarR127J101T2Kind0Row737 ∈ erdos1011LPRows 10 5 6 71 19 2 127 101 2 := by
  apply n41SharedS10A6L5StarR127J101T2Kind0Chunk27_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR127J101T2Kind0Row737_sub
end ProofLab.Erdos1011N41
