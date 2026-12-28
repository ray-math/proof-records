import ProofLab.Erdos1011PriceS10A4L7Base

def erdos1011PriceS10A4L7Range255Domain : List Nat := (erdos1011CapUniverse 10 7 4).filter (fun J => decide (0 ≤ J ∧ J < 1024))
def erdos1011PriceS10A4L7Range255Table : List Erdos1011PriceWitness := [
  ⟨255, 1, 4, 4, 48⟩,
  ⟨255, 2, 4, 4, 48⟩,
  ⟨255, 4, 4, 4, 48⟩,
  ⟨255, 5, 4, 6, 74⟩,
  ⟨255, 8, 4, 4, 48⟩,
  ⟨255, 9, 4, 6, 74⟩,
  ⟨255, 10, 4, 6, 74⟩,
  ⟨255, 16, 4, 4, 48⟩,
  ⟨255, 17, 4, 6, 74⟩,
  ⟨255, 18, 4, 6, 74⟩,
  ⟨255, 20, 4, 6, 74⟩,
  ⟨255, 21, 4, 8, 94⟩,
  ⟨255, 32, 4, 4, 48⟩,
  ⟨255, 33, 4, 6, 74⟩,
  ⟨255, 34, 4, 6, 74⟩,
  ⟨255, 36, 4, 6, 74⟩,
  ⟨255, 37, 4, 8, 94⟩,
  ⟨255, 40, 4, 6, 74⟩,
  ⟨255, 41, 4, 8, 94⟩,
  ⟨255, 42, 4, 8, 94⟩,
  ⟨255, 64, 4, 4, 48⟩,
  ⟨255, 66, 4, 6, 74⟩,
  ⟨255, 68, 4, 6, 74⟩,
  ⟨255, 72, 4, 6, 74⟩,
  ⟨255, 74, 4, 8, 94⟩,
  ⟨255, 80, 4, 6, 74⟩,
  ⟨255, 82, 4, 8, 94⟩,
  ⟨255, 84, 4, 8, 94⟩,
  ⟨255, 128, 4, 4, 48⟩,
  ⟨255, 129, 4, 6, 74⟩,
  ⟨255, 130, 4, 6, 74⟩,
  ⟨255, 132, 4, 6, 74⟩,
  ⟨255, 133, 4, 8, 94⟩,
  ⟨255, 136, 4, 6, 74⟩,
  ⟨255, 137, 4, 8, 94⟩,
  ⟨255, 138, 4, 8, 94⟩,
  ⟨255, 144, 4, 6, 74⟩,
  ⟨255, 145, 4, 8, 94⟩,
  ⟨255, 146, 4, 8, 94⟩,
  ⟨255, 148, 4, 8, 94⟩,
  ⟨255, 149, 4, 8, 104⟩,
  ⟨255, 160, 4, 6, 74⟩,
  ⟨255, 161, 4, 8, 94⟩,
  ⟨255, 162, 4, 8, 94⟩,
  ⟨255, 164, 4, 8, 94⟩,
  ⟨255, 165, 4, 8, 104⟩,
  ⟨255, 168, 4, 8, 94⟩,
  ⟨255, 169, 4, 8, 104⟩,
  ⟨255, 170, 4, 8, 104⟩,
  ⟨255, 192, 4, 6, 74⟩,
  ⟨255, 194, 4, 8, 94⟩,
  ⟨255, 196, 4, 8, 94⟩,
  ⟨255, 200, 4, 8, 94⟩,
  ⟨255, 202, 4, 8, 104⟩,
  ⟨255, 208, 4, 8, 94⟩,
  ⟨255, 210, 4, 8, 104⟩,
  ⟨255, 212, 4, 8, 104⟩,
  ⟨256, 256, 0, 8, 8⟩,
  ⟨257, 1, 8, 8, 16⟩,
  ⟨257, 256, 8, 8, 16⟩,
  ⟨257, 257, 0, 8, 16⟩,
  ⟨258, 2, 8, 8, 16⟩,
  ⟨258, 256, 8, 8, 16⟩,
  ⟨258, 258, 0, 8, 16⟩,
  ⟨259, 1, 8, 8, 24⟩,
  ⟨259, 2, 8, 8, 24⟩,
  ⟨259, 256, 8, 8, 24⟩,
  ⟨259, 257, 8, 8, 32⟩,
  ⟨259, 258, 8, 8, 32⟩,
  ⟨260, 4, 8, 8, 16⟩,
  ⟨260, 256, 8, 8, 16⟩,
  ⟨260, 260, 0, 8, 16⟩,
  ⟨261, 1, 8, 8, 24⟩,
  ⟨261, 4, 8, 8, 24⟩,
  ⟨261, 5, 8, 8, 32⟩,
  ⟨261, 256, 8, 8, 24⟩,
  ⟨261, 257, 8, 8, 32⟩,
  ⟨261, 260, 8, 8, 32⟩,
  ⟨261, 261, 0, 8, 24⟩]

theorem erdos1011PriceS10A4L7Range255Keys : erdos1011PriceS10A4L7Range255Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS10A4L7Range255Domain 255 7 := by decide +kernel

theorem erdos1011PriceS10A4L7Range255Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 10 7 4) erdos1011PriceS10A4L7Limit erdos1011PriceS10A4L7Bad erdos1011PriceS10A4L7Range255Table = true := by
  decide +kernel

theorem erdos1011PriceS10A4L7Range255 {R J : Nat}
    (hR : 255 ≤ R ∧ R < 262) (hJ : J ∈ erdos1011CapUniverse 10 7 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 10 7 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS10A4L7Limit R ∨ (R,J) ∈ erdos1011PriceS10A4L7Bad) := by
  have hJrange : 0 ≤ J ∧ J < 1024 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS10A4L7Range255Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS10A4L7Range255Keys erdos1011PriceS10A4L7Range255Check hR hJdom hsub

#print axioms erdos1011PriceS10A4L7Range255
