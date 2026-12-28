import ProofLab.Erdos1011N41HybridSubsetHelper
namespace ProofLab.Erdos1011N41
def n41SharedS10A6L5StarR255J229T3Kind1Row65 : Erdos1011Row := ⟨[(1558, (1 : Int)), (534, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row66 : Erdos1011Row := ⟨[(1560, (1 : Int)), (536, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row68 : Erdos1011Row := ⟨[(1573, (1 : Int)), (549, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row69 : Erdos1011Row := ⟨[(1574, (1 : Int)), (550, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row71 : Erdos1011Row := ⟨[(1577, (1 : Int)), (553, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row72 : Erdos1011Row := ⟨[(1580, (1 : Int)), (556, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row73 : Erdos1011Row := ⟨[(1581, (1 : Int)), (557, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row74 : Erdos1011Row := ⟨[(1582, (1 : Int)), (558, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row75 : Erdos1011Row := ⟨[(1588, (1 : Int)), (564, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row76 : Erdos1011Row := ⟨[(1590, (1 : Int)), (566, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row77 : Erdos1011Row := ⟨[(1592, (1 : Int)), (568, (1 : Int))], none, some (1 : Int)⟩
def n41SharedS10A6L5StarR255J229T3Kind1Row79 : Erdos1011Row := ⟨[(1605, (1 : Int)), (581, (1 : Int))], none, some (1 : Int)⟩
set_option maxRecDepth 65536 in
def n41SharedS10A6L5StarR255J229T3Kind1Chunk4 : List Erdos1011Row := [n41SharedS10A6L5StarR255J229T3Kind1Row65,n41SharedS10A6L5StarR255J229T3Kind1Row66,n41SharedS10A6L5StarR255J229T3Kind1Row68,n41SharedS10A6L5StarR255J229T3Kind1Row69,n41SharedS10A6L5StarR255J229T3Kind1Row71,n41SharedS10A6L5StarR255J229T3Kind1Row72,n41SharedS10A6L5StarR255J229T3Kind1Row73,n41SharedS10A6L5StarR255J229T3Kind1Row74,n41SharedS10A6L5StarR255J229T3Kind1Row75,n41SharedS10A6L5StarR255J229T3Kind1Row76,n41SharedS10A6L5StarR255J229T3Kind1Row77,n41SharedS10A6L5StarR255J229T3Kind1Row79]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 600000 in
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk4_eq : n41SharedS10A6L5StarR255J229T3Kind1Chunk4 = erdos1011LPSelectRows (coverPreRows 10 5 255 3 (erdos1011CapUniverse 10 5 6) (erdos1011CandPairs 10 5) (erdos1011CoverCandidates 10 5 6 255)) [65, 66, 68, 69, 71, 72, 73, 74, 75, 76, 77, 79] := by
  decide +kernel
theorem n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub : ∀ r ∈ n41SharedS10A6L5StarR255J229T3Kind1Chunk4, r ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  intro r hr
  rw [n41SharedS10A6L5StarR255J229T3Kind1Chunk4_eq] at hr
  apply cover_into_rows (k := 1)
  apply cover_pre_into_rows
  exact erdos1011_lp_selectRows_mem _ _ hr
theorem n41SharedS10A6L5StarR255J229T3Kind1Row65_sub : n41SharedS10A6L5StarR255J229T3Kind1Row65 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact List.mem_cons_self
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row65_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row66_sub : n41SharedS10A6L5StarR255J229T3Kind1Row66 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ List.mem_cons_self)
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row66_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row68_sub : n41SharedS10A6L5StarR255J229T3Kind1Row68 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row68_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row69_sub : n41SharedS10A6L5StarR255J229T3Kind1Row69 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row69_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row71_sub : n41SharedS10A6L5StarR255J229T3Kind1Row71 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row71_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row72_sub : n41SharedS10A6L5StarR255J229T3Kind1Row72 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row72_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row73_sub : n41SharedS10A6L5StarR255J229T3Kind1Row73 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row73_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row74_sub : n41SharedS10A6L5StarR255J229T3Kind1Row74 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row74_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row75_sub : n41SharedS10A6L5StarR255J229T3Kind1Row75 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row75_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row76_sub : n41SharedS10A6L5StarR255J229T3Kind1Row76 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row76_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row77_sub : n41SharedS10A6L5StarR255J229T3Kind1Row77 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row77_sub
theorem n41SharedS10A6L5StarR255J229T3Kind1Row79_sub : n41SharedS10A6L5StarR255J229T3Kind1Row79 ∈ erdos1011LPRows 10 5 6 71 19 2 255 229 3 := by
  apply n41SharedS10A6L5StarR255J229T3Kind1Chunk4_sub
  exact (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))))))))
#print axioms n41SharedS10A6L5StarR255J229T3Kind1Row79_sub
end ProofLab.Erdos1011N41
