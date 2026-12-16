import type { PropertyDef as $PropertyDef } from '@osdk/client';
import { $osdkMetadata } from '../../OntologyMetadata.js';
import type { $ExpectedClientVersion } from '../../OntologyMetadata.js';
import type { CompletionClaim } from './CompletionClaim.js';
import type {
  PropertyKeys as $PropertyKeys,
  ObjectTypeDefinition as $ObjectTypeDefinition,
  ObjectMetadata as $ObjectMetadata,
} from '@osdk/client';
import type {
  ObjectSet as $ObjectSet,
  Osdk as $Osdk,
  OsdkObject as $OsdkObject,
  PropertyValueWireToClient as $PropType,
  SingleLinkAccessor as $SingleLinkAccessor,
} from '@osdk/client';

export namespace AxiomDeclaration {
  export type PropertyKeys =
    | 'axiomId'
    | 'axiomLabel'
    | 'canonicalTargetId'
    | 'createdAt'
    | 'egressPermitted'
    | 'executionMode'
    | 'governanceStatus'
    | 'isConservative'
    | 'isFoundation'
    | 'lastAuditDate'
    | 'ontologyVerificationState'
    | 'repositoryAnchorId'
    | 'statementHash'
    | 'updatedAt'
    | 'validationDigest';

  export interface Links {
    readonly supportedClaims: CompletionClaim.ObjectSet;
  }

  export interface Props {
    /**
     *   property status: active
     *
     *   display name: 'AxiomId'
     */
    readonly axiomId: $PropType['string'];
    /**
     *   property status: active
     *
     *   display name: 'AxiomLabel'
     */
    readonly axiomLabel: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'CanonicalTargetId'
     */
    readonly canonicalTargetId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'CreatedAt'
     */
    readonly createdAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'EgressPermitted'
     */
    readonly egressPermitted: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ExecutionMode'
     */
    readonly executionMode: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'GovernanceStatus'
     */
    readonly governanceStatus: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'IsConservative'
     */
    readonly isConservative: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'IsFoundation'
     */
    readonly isFoundation: $PropType['boolean'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'LastAuditDate'
     */
    readonly lastAuditDate: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'OntologyVerificationState'
     */
    readonly ontologyVerificationState: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'RepositoryAnchorId'
     */
    readonly repositoryAnchorId: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'StatementHash'
     */
    readonly statementHash: $PropType['string'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'UpdatedAt'
     */
    readonly updatedAt: $PropType['timestamp'] | undefined;
    /**
     *   property status: active
     *
     *   display name: 'ValidationDigest'
     */
    readonly validationDigest: $PropType['string'] | undefined;
  }
  export type StrictProps = Props;

  export interface ObjectSet extends $ObjectSet<AxiomDeclaration, AxiomDeclaration.ObjectSet> {}

  export type OsdkInstance<
    OPTIONS extends never | '$rid' = never,
    K extends keyof AxiomDeclaration.Props = keyof AxiomDeclaration.Props,
  > = $Osdk.Instance<AxiomDeclaration, OPTIONS, K>;

  /** @deprecated use OsdkInstance */
  export type OsdkObject<
    OPTIONS extends never | '$rid' = never,
    K extends keyof AxiomDeclaration.Props = keyof AxiomDeclaration.Props,
  > = OsdkInstance<OPTIONS, K>;
}

export interface AxiomDeclaration extends $ObjectTypeDefinition {
  osdkMetadata: typeof $osdkMetadata;
  type: 'object';
  apiName: 'AxiomDeclaration';
  primaryKeyApiName: 'axiomId';
  primaryKeyType: 'string';
  __DefinitionMetadata?: {
    objectSet: AxiomDeclaration.ObjectSet;
    props: AxiomDeclaration.Props;
    linksType: AxiomDeclaration.Links;
    strictProps: AxiomDeclaration.StrictProps;
    requiredProps: 'axiomId';
    apiName: 'AxiomDeclaration';
    description: 'An axiom (A1 through A17) declared in the incidence-theory foundation.';
    displayName: 'Axiom Declaration';
    icon: {
      type: 'blueprint';
      color: '#2D72D2';
      name: 'cube';
    };
    implements: [];
    interfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    inverseInterfaceMap: {
      'gov.DomainGovernedArtifact': {};
    };
    links: {
      supportedClaims: $ObjectMetadata.Link<CompletionClaim, true>;
    };
    pluralDisplayName: '';
    primaryKeyApiName: 'axiomId';
    primaryKeyType: 'string';
    properties: {
      /**
       *   property status: active
       *
       *   display name: 'AxiomId'
       */
      axiomId: $PropertyDef<'string', 'non-nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'AxiomLabel'
       */
      axiomLabel: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'CanonicalTargetId'
       */
      canonicalTargetId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'CreatedAt'
       */
      createdAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'EgressPermitted'
       */
      egressPermitted: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ExecutionMode'
       */
      executionMode: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'GovernanceStatus'
       */
      governanceStatus: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'IsConservative'
       */
      isConservative: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'IsFoundation'
       */
      isFoundation: $PropertyDef<'boolean', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'LastAuditDate'
       */
      lastAuditDate: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'OntologyVerificationState'
       */
      ontologyVerificationState: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'RepositoryAnchorId'
       */
      repositoryAnchorId: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'StatementHash'
       */
      statementHash: $PropertyDef<'string', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'UpdatedAt'
       */
      updatedAt: $PropertyDef<'timestamp', 'nullable', 'single'>;
      /**
       *   property status: active
       *
       *   display name: 'ValidationDigest'
       */
      validationDigest: $PropertyDef<'string', 'nullable', 'single'>;
    };
    rid: 'ri.AxiomDeclaration';
    status: 'ACTIVE';
    titleProperty: 'axiomId';
    type: 'object';
    visibility: undefined;
  };
}

export const AxiomDeclaration = {
  type: 'object',
  apiName: 'AxiomDeclaration',
  osdkMetadata: $osdkMetadata,
  primaryKeyApiName: 'axiomId',
  primaryKeyType: 'string',
  internalDoNotUseMetadata: {
    rid: 'ri.AxiomDeclaration',
  },
} satisfies AxiomDeclaration & { internalDoNotUseMetadata: { rid: string } } as AxiomDeclaration;
