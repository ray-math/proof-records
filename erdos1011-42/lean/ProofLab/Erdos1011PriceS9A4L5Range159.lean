import ProofLab.Erdos1011PriceS9A4L5Base

def erdos1011PriceS9A4L5Range159Domain : List Nat := (erdos1011CapUniverse 9 5 4).filter (fun J => decide (0 ≤ J ∧ J < 512))
def erdos1011PriceS9A4L5Range159Table : List Erdos1011PriceWitness := [
  ⟨159, 1, 6, 6, 48⟩,
  ⟨159, 2, 6, 6, 48⟩,
  ⟨159, 4, 6, 6, 48⟩,
  ⟨159, 5, 6, 8, 72⟩,
  ⟨159, 8, 6, 6, 48⟩,
  ⟨159, 9, 6, 8, 72⟩,
  ⟨159, 10, 6, 8, 72⟩,
  ⟨159, 16, 6, 6, 48⟩,
  ⟨159, 18, 6, 8, 72⟩,
  ⟨159, 20, 6, 8, 72⟩,
  ⟨159, 128, 6, 6, 48⟩,
  ⟨159, 129, 6, 8, 72⟩,
  ⟨159, 130, 6, 8, 72⟩,
  ⟨159, 132, 6, 8, 72⟩,
  ⟨159, 133, 6, 8, 84⟩,
  ⟨159, 136, 6, 8, 72⟩,
  ⟨159, 137, 6, 8, 84⟩,
  ⟨159, 138, 6, 8, 84⟩,
  ⟨159, 144, 6, 8, 72⟩,
  ⟨159, 146, 6, 8, 84⟩,
  ⟨159, 148, 6, 8, 84⟩,
  ⟨160, 32, 8, 8, 16⟩,
  ⟨160, 128, 8, 8, 16⟩,
  ⟨160, 160, 0, 8, 16⟩,
  ⟨161, 1, 8, 8, 24⟩,
  ⟨161, 32, 8, 8, 24⟩,
  ⟨161, 33, 8, 8, 32⟩,
  ⟨161, 128, 8, 8, 24⟩,
  ⟨161, 129, 8, 8, 32⟩,
  ⟨161, 160, 6, 8, 32⟩,
  ⟨161, 161, 0, 8, 24⟩,
  ⟨162, 2, 8, 8, 24⟩,
  ⟨162, 32, 8, 8, 24⟩,
  ⟨162, 34, 8, 8, 32⟩,
  ⟨162, 128, 8, 8, 24⟩,
  ⟨162, 130, 8, 8, 32⟩,
  ⟨162, 160, 6, 8, 32⟩,
  ⟨162, 162, 0, 8, 24⟩,
  ⟨163, 1, 8, 8, 32⟩,
  ⟨163, 2, 8, 8, 32⟩,
  ⟨163, 32, 8, 8, 32⟩,
  ⟨163, 33, 8, 8, 48⟩,
  ⟨163, 34, 8, 8, 48⟩,
  ⟨163, 128, 8, 8, 32⟩,
  ⟨163, 129, 8, 8, 48⟩,
  ⟨163, 130, 8, 8, 48⟩,
  ⟨163, 160, 6, 8, 48⟩,
  ⟨163, 161, 6, 8, 46⟩,
  ⟨163, 162, 6, 8, 46⟩,
  ⟨164, 4, 8, 8, 24⟩,
  ⟨164, 32, 8, 8, 24⟩,
  ⟨164, 36, 8, 8, 32⟩,
  ⟨164, 128, 8, 8, 24⟩,
  ⟨164, 132, 8, 8, 32⟩,
  ⟨164, 160, 6, 8, 32⟩,
  ⟨164, 164, 0, 8, 24⟩,
  ⟨165, 1, 8, 6, 32⟩,
  ⟨165, 4, 8, 6, 32⟩,
  ⟨165, 5, 8, 8, 48⟩,
  ⟨165, 32, 8, 8, 32⟩,
  ⟨165, 33, 8, 8, 48⟩,
  ⟨165, 36, 8, 8, 48⟩,
  ⟨165, 37, 8, 8, 48⟩,
  ⟨165, 128, 8, 8, 32⟩,
  ⟨165, 129, 8, 8, 48⟩,
  ⟨165, 132, 8, 8, 48⟩,
  ⟨165, 133, 8, 8, 48⟩,
  ⟨165, 160, 6, 8, 44⟩,
  ⟨165, 161, 6, 8, 44⟩,
  ⟨165, 164, 6, 8, 44⟩,
  ⟨165, 165, 0, 8, 32⟩]

theorem erdos1011PriceS9A4L5Range159Keys : erdos1011PriceS9A4L5Range159Table.map (fun w => (w.R,w.J)) =
    erdos1011PriceDomainRange erdos1011PriceS9A4L5Range159Domain 159 7 := by decide +kernel

theorem erdos1011PriceS9A4L5Range159Check : erdos1011PriceCheckWitnesses (erdos1011CapUniverse 9 5 4) erdos1011PriceS9A4L5Limit erdos1011PriceS9A4L5Bad erdos1011PriceS9A4L5Range159Table = true := by
  decide +kernel

theorem erdos1011PriceS9A4L5Range159 {R J : Nat}
    (hR : 159 ≤ R ∧ R < 166) (hJ : J ∈ erdos1011CapUniverse 9 5 4)
    (hsub : J &&& R = J) :
    ∃ a b bound : Nat, a < 11 ∧ b < 21 ∧
      erdos1011Row (erdos1011CapUniverse 9 5 4) R J a b ≤ bound ∧
      (bound ≤ erdos1011PriceS9A4L5Limit R ∨ (R,J) ∈ erdos1011PriceS9A4L5Bad) := by
  have hJrange : 0 ≤ J ∧ J < 512 := ⟨Nat.zero_le _,(erdos1011_mem_capUniverse hJ).1⟩
  have hJdom : J ∈ erdos1011PriceS9A4L5Range159Domain := List.mem_filter.mpr ⟨hJ,by simpa only [decide_eq_true_eq] using hJrange⟩
  exact erdos1011_price_witness_of_domain_range erdos1011PriceS9A4L5Range159Keys erdos1011PriceS9A4L5Range159Check hR hJdom hsub

#print axioms erdos1011PriceS9A4L5Range159
